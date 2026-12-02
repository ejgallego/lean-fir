import FirBlueprint.Targets.ScalarFragmentAcceptance
import FirBlueprint.Targets.CoreFragmentUniversal

/-! Concrete scalar executions and the source unboxing compatibility boundary. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.ScalarFragment

namespace FirBlueprint.Targets.ScalarFragment

open FirBlueprint.Targets.CoreFragment (AllObjectFields constructorHostStep objectProjectionHostStep)
open private FirBlueprint.Targets.CoreFragment.relatedWord from FirBlueprint.Targets.CoreFragmentPreservation

namespace Examples

def roundTripRuntime (value : UInt64) : RuntimeState :=
  semanticConstructorResult (semanticBoxResult {} (.uint64 value)) someInfo #[.object (.heap 0)]

private theorem roundTripSource (value : UInt64) :
    ExecEvaluates rejectExternals
      (initialState roundTripProgram roundTripEntry #[.scalar (.uint64 value)])
      (ReturnedObservation (roundTripRuntime value) (.scalar (.uint64 value))) := by
  apply run_done_sound _ _ 16
  cbv

def boolInput (value : Bool) : UInt8 := if value then 1 else 0

def boolResult (value : Bool) : UInt64 := if value then 73 else 41

private theorem boolBranchSource (value : Bool) :
    ExecEvaluates rejectExternals
      (initialState boolBranchProgram boolBranchEntry #[.scalar (.uint8 (boolInput value))])
      (ReturnedObservation {} (.scalar (.uint64 (boolResult value)))) := by
  apply run_done_sound _ _ 8
  cases value <;> rfl

private theorem boolBranchRun (initial : Wasm.Store Host) (value : Bool) :
    Wasm.run 4 boolBranchTarget.wasmModule 0 initial
      [.i32 (UInt32.ofNat (boolInput value).toNat)] boolBranchHosts.env =
      .Success [.i64 (boolResult value)] initial := by
  cases value <;> simp [Wasm.run, Wasm.exec, Wasm.execOne.eq_def,
    boolBranchTarget, boolInput, boolResult,
    Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.ValueType.zero]

/-- Bool dispatch consumes an i32 parameter and returns distinct i64 values
with unchanged runtime on the actual compiled and resolved export. -/
theorem boolScalarBranchPreservation (value : Bool) :
    CompilerAccepted boolBranchProgram boolBranchSymbolic boolBranchTarget boolBranchHosts ∧
    ExecEvaluates rejectExternals
      (initialState boolBranchProgram boolBranchEntry #[.scalar (.uint8 (boolInput value))])
      (ReturnedObservation {} (.scalar (.uint64 (boolResult value)))) ∧
    ConcreteExportTerminatesWith boolBranchHosts.env boolBranchTarget.wasmModule
      boolBranchEntry.toString (initialStore boolBranchSymbolic boolBranchTarget.wasmModule)
      [.i32 (UInt32.ofNat (boolInput value).toNat)]
      (RefinedReturnPost {} (.scalar (.uint64 (boolResult value))) .uint64 []) := by
  refine ⟨boolBranchCompilerAcceptance, boolBranchSource value, 0, rfl, ?_⟩
  refine Wasm.TerminatesWith.of_run 4 _ _ (boolBranchRun _ value) ?_
  exact ⟨initialWitness #[] #[], .i64 (boolResult value),
    ConcreteRuntimeRel.moduleInitial #[] #[] [], rfl, .word64 .uint64, rfl⟩

private abbrev tripInitial := initialStore roundTripSymbolic roundTripTarget.wasmModule

private abbrev boxRuntime (value : UInt64) := semanticBoxResult {} (.uint64 value)

private theorem roundTripHostCalls (value : UInt64) :
    ∃ (boxed complete : Wasm.Store Host) (boxWord optWord fieldWord : Word32)
      (witness : RefinementWitness),
      boxStep .uint64 .tobject tripInitial [.i64 value] =
        .Return [physicalOfLane (.word32 boxWord)] boxed ∧
      (allocCtorFn someInfo #[.tobject] .tobject).invoke boxed [physicalOfLane (.word32 boxWord)] =
        .Return [physicalOfLane (.word32 optWord)] complete ∧
      getTagStep complete [physicalOfLane (.word32 optWord)] =
        .Return [.i64 1] (clearFailure complete) ∧
      (objectProjFn 0).invoke (clearFailure complete) [physicalOfLane (.word32 optWord)] =
        .Return [physicalOfLane (.word32 fieldWord)] (clearFailure complete) ∧
      unboxStep .uint64 (clearFailure complete) [physicalOfLane (.word32 fieldWord)] =
        .Return [.i64 value] (clearFailure complete) ∧
      ConcreteRuntimeRel (clearFailure complete).host.runtime witness (roundTripRuntime value) := by
  let scalar : BoxedScalar := .uint64 value
  let budget := boxScalarAllocationBytes + constructorAllocationBytes someInfo
  have related : ConcreteRuntimeRel tripInitial.host.runtime
      (initialWitness #[] #[]) ({} : RuntimeState) := ConcreteRuntimeRel.moduleInitial #[] #[] []
  have fits : tripInitial.host.runtime.heap.AddressSpaceBudget budget := by
    constructor <;> decide +kernel
  obtain ⟨heap, boxWord, boxed, remaining⟩ :=
    related.heap.frontier.boxScalar_eq_ok_of_budget scalar fits (Nat.le_add_right ..)
  obtain ⟨middle, srcBox, middleWitness, _, _, boxRelated, boxValue, boxSource⟩ :=
    FirTalos.Concrete.ConcreteRuntimeRel.boxScalar related boxed
  have semanticBox : box ({} : RuntimeState) scalar.kind.semanticType scalar.semanticValue =
      .ok (boxRuntime value, .object (.heap 0)) :=
    semanticBox_heap_eq_of_tagged_disallowed _ scalar rfl
  rw [semanticBox] at boxSource
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj boxSource)
  obtain ⟨boxRan, afterBox, boxValue⟩ :=
    boxStep_of_refines (kindEq := (rfl : scalar.kind = .uint64)) boxed semanticBox boxRelated boxValue
  let boxStore := replaceHeap tripInitial heap
  have budgetLeft : boxStore.host.runtime.heap.AddressSpaceBudget (constructorAllocationBytes someInfo) := by
    change heap.AddressSpaceBudget _
    simpa [budget] using remaining
  obtain ⟨complete, optWord, witness, after, optValue, ctorSource, ctorRan, runtime,
      optRepr, _, _, clear, _⟩ :=
    constructorHostStep (initial := boxStore) (fieldKinds := #[.tobject])
      (info := someInfo) (fields := #[.object (.heap 0)])
      afterBox (by decide +kernel) rfl (.cons boxValue .nil) budgetLeft (Nat.le_refl _)
  have allocated : allocCtor (boxRuntime value) someInfo #[.object (.heap 0)] =
      .ok (roundTripRuntime value, .object (.heap 1)) := rfl
  rw [allocated] at ctorSource
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ctorSource)
  have runtimeClear : ConcreteRuntimeRel (clearFailure complete).host.runtime witness
      (roundTripRuntime value) := runtime
  have optRelated : ValueRel witness .tobject (.word32 optWord) (.object (.heap 1)) := by
    exact FirBlueprint.Targets.CoreFragment.relatedWord optRepr
  have tag := getTagStep_of_refines runtime optRelated
    (show getTag (roundTripRuntime value) (.object (.heap 1)) = .ok 1 from rfl)
  obtain ⟨fieldWord, projected, projRelated⟩ := objectProjectionHostStep
    runtimeClear optRelated
    (show getObjectField (roundTripRuntime value) (.object (.heap 1)) 0 = .ok (.object (.heap 0)) from rfl)
  have compatibility : SourceUnboxKindCompatible (roundTripRuntime value) .uint64 (.object (.heap 0)) :=
    .heap _ _ rfl rfl rfl rfl
  have unboxed : unbox (roundTripRuntime value) LCNF.ImpureType.uint64 (.object (.heap 0)) =
      .ok (.scalar (.uint64 value)) := rfl
  obtain ⟨read, concrete, result⟩ :=
    FirTalos.Concrete.ConcreteRuntimeRel.unboxFacts_of_sourceCompatible runtimeClear
      projRelated compatibility unboxed
  obtain ⟨unboxRan, _, _⟩ := unboxStep_of_refines runtimeClear concrete unboxed result.1
  have scalarEq : read = scalar := by
    have same := result.2
    cases read <;> simp [scalar, BoxedScalar.semanticValue] at same ⊢
    exact same.symm
  subst read
  refine ⟨boxStore, complete, boxWord, optWord, fieldWord, witness, boxRan, ctorRan, tag, ?_, ?_, runtimeClear⟩
  · simpa [clearFailure] using projected
  · simpa [clearFailure, scalar, BoxedScalar.lane, physicalOfLane] using unboxRan

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The actual export boxes every input, passes an Option.some through a local
call, and returns the original word through its i64 result lane. -/
theorem uint64BoxRoundTripPreservation (value : UInt64) :
    CompilerAccepted roundTripProgram roundTripSymbolic roundTripTarget roundTripHosts ∧
    ExecEvaluates rejectExternals
      (initialState roundTripProgram roundTripEntry #[.scalar (.uint64 value)])
      (ReturnedObservation (roundTripRuntime value) (.scalar (.uint64 value))) ∧
    ConcreteExportTerminatesWith roundTripHosts.env roundTripTarget.wasmModule
      roundTripEntry.toString tripInitial [.i64 value]
      (RefinedReturnPost (roundTripRuntime value) (.scalar (.uint64 value)) .uint64 []) := by
  obtain ⟨boxed, complete, boxWord, optWord, fieldWord, witness, boxRan, ctorRan, tagRan,
    projRan, unboxRan, related⟩ := roundTripHostCalls value
  refine ⟨roundTripCompilerAcceptance, roundTripSource value, 5, ?_, ?_⟩
  · cbv
  have ran : Wasm.run 4 roundTripTarget.wasmModule 5 tripInitial [.i64 value]
      roundTripHosts.env = .Success [.i64 value] (clearFailure complete) := by
    simp [Wasm.run, Wasm.exec, Wasm.execOne.eq_def, roundTripTarget, roundTripHosts,
      roundTripSymbolic, ResolvedHosts.env, FirTalos.importDecl, runtimeImport, RuntimeOp.signature,
      Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.ValueType.zero,
      boxFn, getTagFn, unboxFn, boxRan, ctorRan, tagRan, projRan, unboxRan]
  refine Wasm.TerminatesWith.of_run 4 _ _ ran ?_
  exact ⟨witness, .i64 value, related, rfl, .word64 .uint64, rfl⟩

end Examples

namespace Counterexample

private def badUnboxEntry : Name := .num .anonymous 4

private def badUnboxProgram : Fir.LeanIR.ImpureProgram := ⟨#[{
  name := badUnboxEntry
  params := #[{
    fvarId := ⟨`input⟩
    binderName := `input
    type := LCNF.ImpureType.uint64
    borrow := true }]
  type := LCNF.ImpureType.uint8
  value := .code <|
    .let { fvarId := ⟨`box⟩, binderName := `box, type := LCNF.ImpureType.tobject,
           value := .box LCNF.ImpureType.uint64 ⟨`input⟩ } <|
    .let { fvarId := ⟨`result⟩, binderName := `result, type := LCNF.ImpureType.uint8,
           value := .unbox ⟨`box⟩ } <|
    .return ⟨`result⟩
  levelParams := []
  recursive := false
  inlineAttr? := none }]⟩

private abbrev badRuntime := semanticBoxResult {} (.uint64 41)

private theorem badUnboxReturn (value : UInt64) :
    runProgram 8 rejectExternals badUnboxProgram badUnboxEntry #[.scalar (.uint64 value)] =
      .done (ReturnedObservation (semanticBoxResult {} (.uint64 value)) (.scalar (.uint64 value))) := by
  cbv

/-- All object-field and allocation premises hold from the empty state.
A successful heap unbox still returns the stored UInt64 at a UInt8 annotation,
so there is no concrete return postcondition at the declared ABI. -/
theorem objectFieldTypingDoesNotSuffice :
    ∃ (program : Fir.LeanIR.ImpureProgram) (entry : Name) (initial : Wasm.Store Host)
      (witness : RefinementWitness) (decl : LCNF.Decl .impure),
      ScalarProgram program entry ∧
      program.findDecl? entry = some decl ∧ scalarAbi? decl.type = some .uint8 ∧
      ConcreteRuntimeRel initial.host.runtime witness ({} : RuntimeState) ∧
      initial.host.failure? = none ∧ AllObjectFields ({} : RuntimeState) ∧
      initial.host.runtime.heap.AddressSpaceBudget boxScalarAllocationBytes ∧
      ValueRel witness .uint64 (.word64 41) (.scalar (.uint64 41)) ∧
      runProgram 8 rejectExternals program entry #[.scalar (.uint64 41)] =
        .done (ReturnedObservation badRuntime (.scalar (.uint64 41))) ∧
      (∀ (store : Wasm.Store Host) (results : List Wasm.Value),
        ¬ RefinedReturnPost badRuntime (.scalar (.uint64 41)) .uint8 [] store results) := by
  let initial := initialStore Examples.boolBranchSymbolic Examples.boolBranchTarget.wasmModule
  refine ⟨badUnboxProgram, badUnboxEntry, initial, initialWitness #[] #[],
    badUnboxProgram.decls[0], by decide +kernel, rfl, rfl,
    ConcreteRuntimeRel.moduleInitial #[] #[] [], rfl, ?_, ?_, .uint64, badUnboxReturn 41, ?_⟩
  · simp [AllObjectFields]
  · constructor <;> decide +kernel
  · rintro store results ⟨_, _, _, _, represented, _⟩
    cases represented.semanticValueAtAbi

end Counterexample

end FirBlueprint.Targets.ScalarFragment
