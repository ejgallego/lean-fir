import FirBlueprint.Targets.UnifiedKnownBoxParam
import FirBlueprint.Targets.UnifiedNamedExecution
import FirTalos.ConcreteObservationSensitivity

/-! Compile and execute the represented-parameter round trip through the
production unified lowerer and concrete runner. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)
open FirBlueprint.Targets.UnifiedFragment.KnownBoxParam
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.KnownBoxParamCompiled

def spec : KnownParameterRoundTrip :=
  { parameter, boxed := boxDecl, result := unboxDecl,
    parameterType := rfl, boxedType := rfl, boxedValue := rfl,
    resultType := rfl, resultValue := rfl }

def program : ImpureProgram := checkedProgram spec

def sourceDecl : LCNF.Decl .impure := declaration spec.parameter (sourceBody spec)

def sourceEnv (x : UInt64) : Env := parameterEnv spec x

set_option maxRecDepth 8192 in
theorem admitted : UnifiedProgram program entry := by
  apply (checkUnifiedProgram_iff program entry).mp
  cbv

/-! The exact source budget is one real heap box. The successful unbox is
certified from the box result itself, including all UInt64 bit patterns. -/
theorem sourceBudget (x : UInt64) :
    UnifiedExecutionBudget program [] {} (sourceEnv x) (sourceBody spec)
      (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).1
      (.returned (representedScalar x))
      boxScalarAllocationBytes := by
  change UnifiedExecutionBudget program [] {} (sourceEnv x)
    (.let spec.boxed (.let spec.result (.return spec.result.fvarId)))
    (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).1
    (.returned (representedScalar x)) boxScalarAllocationBytes
  refine .letBind (headBytes := boxScalarAllocationBytes) (tailBytes := 0) (middle :=
      (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).1)
      (value := (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).2)
      ?_ ?_
  · refine .box (program := program) (runtime := {}) (env := sourceEnv x)
      (decl := spec.boxed)
      (scalar := representedScalar x) (type := LCNF.ImpureType.uint64)
      (middle := (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).1)
      (value := (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).2)
      spec.boxedValue ?_ ?_
    · change Fir.LeanIR.Impure.lookup
        (Fir.LeanIR.Impure.bind [] spec.parameter.fvarId (representedScalar x))
        spec.parameter.fvarId = some (representedScalar x)
      exact Fir.LeanIR.Impure.lookup_bind_self _ _ _
    exact FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.box_eq {} x
  · refine .letBind (headBytes := 0) (tailBytes := 0) (decl := spec.result)
      (middle := (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).1)
      (value := representedScalar x) ?_ (.ret ?_)
    · refine .unbox (program := program)
        (runtime := (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).1)
        (env := Fir.LeanIR.Impure.bind (sourceEnv x) spec.boxed.fvarId
          (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).2)
        (decl := spec.result)
        (value := representedScalar x) spec.resultValue ?_
        (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.unbox_boxed {} x) ?_
      · exact Fir.LeanIR.Impure.lookup_bind_self _ _ _
      · intro kind type
        have kindType : LCNF.ImpureType.uint64 = kind.semanticType :=
          spec.resultType.symm.trans type
        have kindEq : kind = .uint64 := by
          cases kind <;> first | rfl | exact absurd (congrArg Expr.constName! kindType) (by decide +kernel)
        subst kind
        exact (unboxCompatible_iff
          (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.unbox_boxed {} x)).mpr
          ⟨.uint64 x, rfl, rfl⟩
    · exact Fir.LeanIR.Impure.lookup_bind_self _ _ _

private def freshStore (symbolic : Fir.Wasm.Module) (target : AdaptedModule) :
    Wasm.Store Host := initialStore symbolic target.wasmModule unifiedProvider

private theorem freshExecutionState (symbolic : Fir.Wasm.Module) (target : AdaptedModule) :
    ExecutionState unifiedProvider {} (freshStore symbolic target)
      (initialWitness (closureDispatch symbolic) (closureDescriptors symbolic))
      boxScalarAllocationBytes := by
  refine ⟨ConcreteRuntimeRel.moduleInitial (closureDispatch symbolic)
      (closureDescriptors symbolic) (cacheDeclarations symbolic), ?_, rfl, rfl,
    ⟨rfl, rfl⟩, ?_⟩
  · simp [FirBlueprint.Targets.CoreFragment.AllObjectFields]
  · constructor
    · change 0 < heapBase
      decide +kernel
    · change heapBase + boxScalarAllocationBytes ≤ wordModulus
      decide +kernel

private theorem sourceParameters (x : UInt64) :
    bindParams sourceDecl.params #[representedScalar x] = .ok (sourceEnv x) := rfl

private theorem argumentRel (witness : RefinementWitness) (x : UInt64) :
    ConstructorArgumentsRelated
      witness [.uint64] ([.i64 x].reverse) [representedScalar x] := by
  simpa using (ConstructorArgumentsRelated.cons (witness := witness)
    (kind := .uint64) (physical := .i64 x) (semantic := representedScalar x)
    (.word64 .uint64) .nil)

/-- The production lowerer accepts this scalar parameter and result ABI. The
source run uses the exact one-box allocation charge; the fresh concrete export
returns the original i64 word for every UInt64, including values with the high
bit set. -/
theorem compiledRunner (x : UInt64) :
    ∃ symbolic target hosts sourceFuel index wasmFuel final,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧
      FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      runProgram sourceFuel validationExternals program entry #[representedScalar x] {} =
        .done (ReturnedObservation
          (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).1
          (representedScalar x)) ∧
      target.wasmModule.findExport entry.toString = some index ∧
      Wasm.run wasmFuel target.wasmModule index (freshStore symbolic target) [.i64 x] hosts.env =
        .Success [.i64 x] final ∧
      final.host.failure? = none ∧
      ∃ witness,
      ConcreteRuntimeRel final.host.runtime witness
        (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).1 := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, executions⟩ :=
    unifiedNamedExecution (program := program) (entry := entry) (decl := sourceDecl)
      (body := sourceBody spec) (paramKinds := #[.uint64]) (resultKind := .uint64)
      admitted rfl rfl (by decide) (by cbv) (by cbv)
  let witness := initialWitness (closureDispatch symbolic) (closureDescriptors symbolic)
  let start := freshStore symbolic target
  have state : ExecutionState unifiedProvider {} start witness boxScalarAllocationBytes := by
    simpa [start, witness, freshStore] using freshExecutionState symbolic target
  obtain ⟨sourceCompletes, targetTerminates⟩ :=
    executions (runtime := {}) (initial := start) (w := witness)
      (bytes := boxScalarAllocationBytes) (args := #[representedScalar x])
      (env := sourceEnv x)
      (final := (FirBlueprint.Targets.UnifiedFragment.KnownBoxParam.boxed {} x).1)
      (value := representedScalar x) (physical := [.i64 x])
      state (sourceParameters x) (argumentRel witness x) (sourceBudget x)
  obtain ⟨sourceFuel, sourceRun⟩ := sourceCompletes
  have sourceResult := sourceRun sourceFuel (Nat.le_refl _)
  obtain ⟨index, exported, targetTerminates⟩ := targetTerminates
  obtain ⟨wasmFuel, allFuel⟩ := targetTerminates
  obtain ⟨values, final, ran, post⟩ := allFuel wasmFuel (Nat.le_refl _)
  have resultValues : values = [.i64 x] := post.uint64_values
  obtain ⟨targetWitness, _, related, clear, _, _⟩ := post
  refine ⟨symbolic, target, hosts, sourceFuel, index, wasmFuel, final,
    lowered, validated, adapted, resolved, sourceResult, exported, ?_, clear,
    ⟨targetWitness, related⟩⟩
  simpa [resultValues] using ran

end FirBlueprint.Targets.UnifiedFragment.KnownBoxParamCompiled
