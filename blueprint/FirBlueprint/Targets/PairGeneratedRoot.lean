import FirBlueprint.Targets.PairGeneratedExport
import FirBlueprint.Targets.PairEntryBudget
import FirBlueprint.Targets.PairRootFrame
import FirBlueprint.Targets.PairRootOperands
import FirBlueprint.Targets.PairRootObstruction
import FirBlueprint.Targets.PairFullTrace
import FirBlueprint.Targets.PairEntrySafety
import FirBlueprint.Targets.PairInvariantCriterion
import FirBlueprint.Targets.PairScheduleLowered
import FirBlueprint.Targets.PairScheduleExport
import FirBlueprint.Targets.PairPhysicalAnswer
import FirBlueprint.Contracts.SuccessfulExport
import FirBlueprint.Targets.PairValidatedFocus
import FirBlueprint.Targets.PairInitialWorld
import FirBlueprint.Targets.PairPapBoundary
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairProgramReturn
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


variable (q : Invocation)

open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

variable {compiled : UnifiedCompilation}

/-- The compiler root exists with the actual symbolic row, argument stack
and initial store. The retained reserve pays for exactly one capture. -/
theorem generated_entry (checked : checkUnifiedCompilation q.source = .ok compiled)
    (ha : q.a.toNat ≤ maxImmediatePayload) (hb : q.b.toNat ≤ maxImmediatePayload) :
    let sym := compiled.symbolic
    let target := compiled.target
    ∃ ctx, ∃ row : ConcreteGeneratedInternalDeclaration q.source (entry q.steps)
        ctx (body q.steps) sym (entryRow q.steps) target,
      ∃ spec : ConcreteSupportedExport q.source ctx (body q.steps) sym (entryRow q.steps)
        target compiled.hosts "main",
      spec.targetFunction = row.targetFunction ∧
      spec.sourceDeclaration = entry q.steps ∧ spec.sourceResultKind = .tobject ∧
      ctx.closureCandidates? = none ∧
      LCNFEntryCondition spec rejectExternals [] allocation {} q.parameters
        (initialStore sym target.wasmModule)
        (initialWitness sym.closureDispatch sym.closureDescriptors) q.inputs := by
  obtain ⟨lowered, _, adapted, resolved⟩ := compilationEquations checked
  obtain ⟨ctx, fn, row, spec, same, decl, kind, table, rfl⟩ :=
    q.generated_export lowered adapted resolved
  obtain ⟨bound, _, represented, _, arity, _⟩ := q.rootOperands row ha hb
  obtain ⟨_, cacheOk, _⟩ := q.allocated_budget checked
  have frame := rootFrame row adapted cacheOk
    (entry_declarationParameterKinds? q.first q.steps) bound represented
    (reserve := allocation) (by decide)
  refine ⟨ctx, row, spec, same, decl, kind, table, ?_⟩
  unfold LCNFEntryCondition
  rw [same]
  exact ⟨arity, frame.1⟩

/-- This particular validated, well-funded entry precludes the current
admission and invariant routes. The same source body returns successfully. -/
theorem creation_boundary (checked : checkUnifiedCompilation q.source = .ok compiled)
    (ha : q.a.toNat ≤ maxImmediatePayload) (hb : q.b.toNat ≤ maxImmediatePayload) :
    let sym := compiled.symbolic
    let target := compiled.target
    let hosts := compiled.hosts
    ExecEvaluates rejectExternals q.initialBody (ReturnedObservation q.consumed q.answer) ∧
    (¬ ConcreteStructuredCompilerCurrentStepAdmission q.source sym target hosts rejectExternals) ∧
    (¬ ConcreteStructuredSourceReadyAt q.source sym target hosts rejectExternals q.initialBody) ∧
    (∀ schema, ¬ ConcreteStructuredSchemaSourceReadyAt schema q.source sym target hosts
      rejectExternals q.initialBody) ∧
    (¬ ∃ inv, ConcreteStructuredSourceInvariantLaws q.source sym target hosts
      rejectExternals inv ∧ inv q.start) ∧
    ¬ ConcreteStructuredReachablySourceReady q.source sym target hosts rejectExternals q.start := by
  obtain ⟨_, row, spec, _, _, _, _, entry⟩ := q.generated_entry checked ha hb
  have failed := q.initialBody_not_sourceReadyAt spec row.contextCaches entry
  exact ⟨q.initialBody_evaluates _, q.not_currentStepAdmission spec row.contextCaches entry,
    failed, fun _ => q.initialBody_not_schemaSourceReadyAt spec row.contextCaches entry,
    q.entry_obstruction failed⟩

/-- The selected argument can be read back from every sufficiently
fuelled execution of the generated export. A word may be a promoted tag. -/
theorem decoded_result (checked : checkUnifiedCompilation q.source = .ok compiled)
    (bound : q.steps.length + 9 ≤ UInt32.size)
    (ha : q.a.toNat ≤ maxImmediatePayload) (hb : q.b.toNat ≤ maxImmediatePayload)
    (provider : ConcreteExternalImpl) (tail : List Wasm.Value) :
    ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule "main"
      (initialStore compiled.symbolic compiled.target.wasmModule provider) (q.inputs ++ tail)
      (fun final results =>
        RefinedReturnPost q.consumed q.answer .tobject tail final results ∧
        ∃ word : Word32, results = .i32 (UInt32.ofNat word.value) :: tail ∧
          readTag final.host.runtime.heap word = .ok (if q.first then q.a else q.b)) := by
  obtain ⟨lowered, size⟩ := q.lowered_schedule
  have same := Except.ok.inj ((compilationEquations checked).1.symm.trans lowered)
  have fits : compiled.symbolic.imports.size ≤ UInt32.size := by
    rw [same]
    exact size.trans bound
  obtain ⟨idx, found, threshold, runs⟩ :=
    (q.checked_export_returns checked fits ha hb).2.2 provider tail
  refine ⟨idx, found, threshold, ?_⟩
  intro fuel enough
  obtain ⟨results, final, run, post⟩ := runs fuel enough
  obtain ⟨_, word, stack, decoded, _⟩ := q.refinedReturnPost_answer post
  exact ⟨results, final, run, post, word, stack, decoded⟩

/-- Both projections accept any pair of encodable tags. At the
*same* checked compilation and initial store, the export returns the
right payload despite the obstruction to compiler current-step admission. -/
theorem projection_boundary (first : Bool) :
    ∃ compiled, checkUnifiedCompilation (program first schedule) = .ok compiled ∧
      ∀ a b : UInt64, a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
      let request : Invocation := ⟨first, schedule, a, b, 1, rfl⟩
      let sym := compiled.symbolic
      let target := compiled.target
      let initial := initialStore sym target.wasmModule
      let w := initialWitness sym.closureDispatch sym.closureDescriptors
      (∃ ctx, ∃ spec : ConcreteSupportedExport request.source ctx (body schedule) sym
          (entryRow schedule) target compiled.hosts "main",
        LCNFEntryCondition spec rejectExternals [] 40 {} request.parameters
          initial w request.inputs) ∧
      ExecEvaluates rejectExternals request.initialBody
        (ReturnedObservation request.consumed request.answer) ∧
      (¬ ConcreteStructuredCompilerCurrentStepAdmission request.source sym target
        compiled.hosts rejectExternals) ∧
      (¬ ConcreteStructuredReachablySourceReady request.source sym target compiled.hosts
        rejectExternals request.start) ∧
      ConcreteExportTerminatesWith compiled.hosts.env target.wasmModule "main"
        initial request.inputs (fun final results =>
          RefinedReturnPost request.consumed request.answer .tobject [] final results ∧
          ∃ word : Word32, results = [.i32 (UInt32.ofNat word.value)] ∧
            readTag final.host.runtime.heap word = .ok (if first then a else b)) := by
  obtain ⟨compiled, checked, _⟩ := projection_accepted first
  refine ⟨compiled, checked, ?_⟩
  intro a b ha hb
  let request : Invocation := ⟨first, schedule, a, b, 1, rfl⟩
  obtain ⟨ctx, _, spec, _, _, _, _, entry⟩ := request.generated_entry checked ha hb
  obtain ⟨returns, obstruction, _, _, _, failed⟩ := request.creation_boundary checked ha hb
  refine ⟨⟨ctx, spec, entry⟩, returns, obstruction, failed, ?_⟩
  exact request.decoded_result checked (by change 2 + 9 ≤ UInt32.size; decide)
    ha hb rejectExternalImpl []

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
