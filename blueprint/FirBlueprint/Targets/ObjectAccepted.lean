import FirBlueprint.Targets.ObjectImportShape
import FirBlueprint.Targets.ObjectModuleShape
import FirBlueprint.Targets.ObjectCallerValid
import FirBlueprint.Targets.ObjectModuleValid
import FirBlueprint.Targets.ObjectResolve
import FirBlueprint.Targets.ObjectPhysicalValid
import FirBlueprint.Targets.ObjectAdapter
import FirBlueprint.Targets.ObjectAdaptTape
import FirBlueprint.Targets.ObjectGeneratedExport
import FirBlueprint.Targets.ObjectRootOperands
import FirBlueprint.Targets.ObjectBudget
import FirBlueprint.Targets.ObjectEntryObstruction
import FirBlueprint.Targets.PairRootFrame
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)


open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

/-- Both internal functions and every import are checked, including the
extra partial-application import in the tagged layout. -/
theorem valid : validateModule s.symbolic = .ok () :=
  s.module_valid (s.module_shape s.import_keys s.import_names s.import_prefix s.operations_valid)
    s.caller_valid

/-- The compiler produces the specified symbolic and physical modules.
The resolved hosts have the same ordering as the first uses in the code. -/
theorem accepted :
    ∃ compiled, checkUnifiedCompilation s.source = .ok compiled ∧
      compiled.symbolic = s.symbolic ∧
      compiled.target.wasmModule = s.physical s.symbolic ∧
      compiled.hosts.hosts.map (·.key) = s.operations.toList.map ImportKey.runtime ∧
      compiled.hosts.hosts.length = if s.taggedBinder then 9 else 8 := by
  obtain ⟨target, adapted, eq⟩ :=
    s.adapt_symbolic s.valid s.callerRow_body_adapted s.physical_valid
  obtain ⟨hosts, resolved⟩ := s.resolved s.valid
  refine ⟨⟨s.symbolic, target, hosts⟩, ?_, rfl, eq, s.resolved_keys resolved, s.resolved_length resolved⟩
  simp only [checkUnifiedCompilation, s.lowered, Except.mapError, Bind.bind, Except.bind,
    adapted, resolved, pure, Except.pure]

variable {compiled : UnifiedCompilation} (a b : UInt64)

/-- The exported entry has exactly the generated slot layout, its effective
result kind and the forty-byte reserve needed to allocate the closure. -/
theorem generated_entry (checked : checkUnifiedCompilation s.source = .ok compiled)
    (ha : a.toNat ≤ maxImmediatePayload) (hb : b.toNat ≤ maxImmediatePayload) :
    let sym := compiled.symbolic
    let target := compiled.target
    ∃ row : ConcreteGeneratedInternalDeclaration s.source s.caller s.ctx s.code sym s.callerRow target,
      ∃ spec : ConcreteSupportedExport s.source s.ctx s.code sym s.callerRow target compiled.hosts "main",
      spec.targetFunction = row.targetFunction ∧ spec.sourceDeclaration = s.caller ∧
      spec.sourceResultKind = kind s.taggedBinder ∧
      LCNFEntryCondition spec rejectExternals [] Invocation.allocation {} (pair a b).parameters
        (initialStore sym target.wasmModule)
        (initialWitness sym.closureDispatch sym.closureDescriptors) (pair a b).inputs := by
  obtain ⟨lowered, _, adapted, resolved⟩ := compilationEquations checked
  obtain ⟨ctx, fn, row, spec, same, decl, result, _, rfl, rfl⟩ :=
    s.generated_export lowered adapted resolved
  obtain ⟨bound, _, represented, _, arity, _⟩ := s.rootOperands a b row ha hb
  have frame := Invocation.rootFrame row adapted (s.cache lowered)
    s.caller_declarationParameterKinds? bound represented
    (reserve := Invocation.allocation) (by decide)
  refine ⟨row, spec, same, decl, result, ?_⟩
  unfold LCNFEntryCondition
  rw [same]
  exact ⟨arity, frame.1⟩

/-- The compiler accepts all four variants with sufficient space to enter.
Even the variant that meets the directional test at saturation falls
outside the existing admission rule at the earlier capture. -/
theorem accepted_boundary :
    ∃ compiled, checkUnifiedCompilation s.source = .ok compiled ∧
      compiled.target.wasmModule = s.physical s.symbolic ∧
      ∀ a b : UInt64, a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
      let sym := compiled.symbolic
      let target := compiled.target
      let hosts := compiled.hosts
      ExecEvaluates rejectExternals (s.entryBody a b)
        (ReturnedObservation (pair a b).consumed (.object (.tagged b))) ∧
      (¬ ConcreteStructuredCompilerCurrentStepAdmission s.source sym target hosts rejectExternals) ∧
      (¬ ConcreteStructuredSourceReadyAt s.source sym target hosts rejectExternals (s.entryBody a b)) ∧
      (∀ schema, ¬ ConcreteStructuredSchemaSourceReadyAt schema s.source sym target hosts
        rejectExternals (s.entryBody a b)) ∧
      (¬ ∃ inv, ConcreteStructuredSourceInvariantLaws s.source sym target hosts rejectExternals inv ∧
        inv (s.start a b)) ∧
      (¬ ConcreteStructuredReachablySourceReady s.source sym target hosts rejectExternals (s.start a b)) ∧
      (¬ ∃ inv, ConcreteStructuredSchemaSourceInvariantLaws s.source sym target hosts rejectExternals inv ∧
        ∃ schema, inv (s.start a b) schema) := by
  obtain ⟨compiled, checked, _, same, _⟩ := s.accepted
  refine ⟨compiled, checked, same, ?_⟩
  intro a b ha hb
  obtain ⟨row, spec, _, _, _, entry⟩ := s.generated_entry a b checked ha hb
  exact s.entry_creation_boundary a b spec row.contextCaches entry

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
