import Fir.Compiler.LCNF.Reify
import Fir.Validation.Corpus
import FirTalos.ConcreteSupportedPipeline
import Lean.Elab.Command

/-!
# Captured UInt64 identity: parameterized concrete ingress

The program below is constructor-quoted and kernel-checked from the actual
original source declaration. This establishes structural capture provenance,
not correctness of Lean's compilation to final LCNF. The entry theorem keeps
its generated row and opaque static classifier equation explicit; it does not
assert a closed supported package, a full LCNF entry frame, or export execution.
-/

open Lean Lean.Compiler Elab Command
open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness
namespace FirBlueprint.Targets

run_cmd do
  let captured ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``Fir.Validation.Corpus.Source.idUInt64
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact
    `FirBlueprint.Targets.uint64IdentityProgram captured
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    `FirBlueprint.Targets.uint64IdentityProgram
    ``Fir.Validation.Corpus.Source.idUInt64
    `FirBlueprint.Targets.uint64IdentityDeclaration
/-- The actual captured parameter, not a handwritten local identifier.
This proof-only projection is noncomputable because of the existing confirmed
retained-projection codegen issue; kernel reduction still checks its fields. -/
noncomputable def uint64IdentityParameter : LCNF.Param .impure :=
  uint64IdentityDeclaration.params[0]!

/-- Kernel-checked source selection, singleton parameter/type and return shape.
No semantic source-to-LCNF bridge or native decision is asserted here. -/
theorem uint64IdentityCaptureShape :
    uint64IdentityDeclaration.name = ``Fir.Validation.Corpus.Source.idUInt64 ∧
    uint64IdentityProgram.decls.size = 1 ∧
    uint64IdentityDeclaration.params = #[uint64IdentityParameter] ∧
    uint64IdentityParameter.type = LCNF.ImpureType.uint64 ∧
    uint64IdentityDeclaration.value =
      .code (.return uint64IdentityParameter.fvarId) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- For the identical generated declaration row, a UInt64 parameter enters in
its exact i64 lane for every value. Runtime initialization, clear failure,
local representation and parameter count are conclusions. Static parameter
classification remains the stated premise; no dynamic entry relation, full
cache/reuse/ABI frame or future execution is supplied. -/
theorem uint64IdentitySelectedEntry
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    (row : FirTalos.Concrete.ConcreteGeneratedInternalDeclaration
      uint64IdentityProgram uint64IdentityDeclaration context
      (.return uint64IdentityParameter.fvarId) sourceModule sourceFunction target)
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (value : UInt64) :
    FirTalos.Concrete.StateRelated sourceFunction {}
      (bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value)))
      (FirTalos.Concrete.initialStore sourceModule target.wasmModule)
      (row.targetFunction.toLocals [.i64 value])
      (initialWitness (FirTalos.Concrete.closureDispatch sourceModule)
        (FirTalos.Concrete.closureDescriptors sourceModule)) ∧
    ([.i64 value] : List Wasm.Value).length = row.targetFunction.numParams := by
  have bound : bindParams uint64IdentityDeclaration.params
      #[.scalar (.uint64 value)] =
      .ok (bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value))) := by
    rfl
  have arguments : FirTalos.Concrete.ConstructorArgumentsRelated
      (initialWitness (FirTalos.Concrete.closureDispatch sourceModule)
        (FirTalos.Concrete.closureDescriptors sourceModule))
      [.uint64] [.i64 value] [.scalar (.uint64 value)] :=
    .cons (.word64 .uint64) .nil
  have locals : FirTalos.Concrete.EnvLocalsRelated
      (initialWitness (FirTalos.Concrete.closureDispatch sourceModule)
        (FirTalos.Concrete.closureDescriptors sourceModule))
      (functionBindings sourceFunction)
      (bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value)))
      (row.targetFunction.toLocals [.i64 value]) :=
    row.entryEnvLocalsRelatedOfBoundParameters classified bound arguments
  refine ⟨⟨?_, rfl, locals⟩, ?_⟩
  · simpa [FirTalos.Concrete.initialStore, FirTalos.Concrete.initialHost,
      MemoryState.initial] using
      ConcreteRuntimeRel.moduleInitial
        (FirTalos.Concrete.closureDispatch sourceModule)
        (FirTalos.Concrete.closureDescriptors sourceModule)
        (FirTalos.Concrete.cacheDeclarations sourceModule)
  · have parameterBindings : sourceFunction.params.toList =
        [(uint64IdentityParameter.fvarId, .uint64)] := by
      simpa [uint64IdentityCaptureShape.2.2.1] using
        row.sourceParameterBindings classified
    have signature := FirTalos.Correctness.function_preserves_signature row.functionAdapted
    simp [Wasm.Function.numParams, signature.1, parameterBindings]

end FirBlueprint.Targets
