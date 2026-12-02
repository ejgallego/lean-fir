import FirBlueprint.Targets.ScalarFragmentLowering
import FirBlueprint.Targets.NatFragmentAcceptance
import FirTalos.ConcreteSupportedPipeline

/-! Production validation, adaptation and host resolution for the scalar witnesses. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open FirBlueprint.Contracts.ScalarFragment
open FirTalos (AdaptedModule SourceMap FunctionOrigin importDecl adapt)
open private validateModuleShapeWithIndex from Fir.Wasm.Validate

namespace FirBlueprint.Targets.ScalarFragment

/-- All four successful production equations for a fixed impure program. -/
def CompilerAccepted (program : Fir.LeanIR.ImpureProgram)
    (symbolic : Fir.Wasm.Module) (target : AdaptedModule) (hosts : ResolvedHosts) : Prop :=
  lowerSupported program = .ok symbolic ∧
  validateModule symbolic = .ok () ∧
  adapt symbolic = .ok target ∧
  resolveHosts symbolic = .ok hosts

namespace Examples

private def sourceMap (source : Fir.Wasm.Module) : SourceMap :=
  { functionOrigins := source.imports.map (FunctionOrigin.import ·.key) ++
      source.functions.map (FunctionOrigin.definition ·.name) }

def roundTripTarget : AdaptedModule :=
  { sourceMap := sourceMap roundTripSymbolic
    wasmModule := {
      imports := roundTripSymbolic.imports.toList.map importDecl
      funcs := [
        { params := [.i64], results := [.i64], locals := [.i32, .i32, .i64],
          body := [.localGet 0, .call 0, .localSet 1, .localGet 1, .call 1, .localSet 2,
            .localGet 2, .call 6, .localSet 3, .localGet 3, .ret] },
        { params := [.i32], results := [.i64], locals := [.i32, .i64, .i64],
          body := [.localGet 0, .call 2, .constI64 1, .eqI64,
            .iff 0 0 [.localGet 0, .call 3, .localSet 1,
                .localGet 1, .call 4, .localSet 2, .localGet 2, .ret]
              [.constI64 0, .localSet 3, .localGet 3, .ret], .unreachable] }]
      exports := [{ name := roundTripEntry.toString, funcIdx := 5 },
        { name := roundTripHelper.toString, funcIdx := 6 }] } }

def boolBranchTarget : AdaptedModule :=
  { sourceMap := sourceMap boolBranchSymbolic
    wasmModule := {
      funcs := [{
        params := [.i32]
        results := [.i64]
        locals := [.i64, .i64]
        body := [.localGet 0, .const 0, .eq,
          .iff 0 0 [.constI64 41, .localSet 1, .localGet 1, .ret]
            [.localGet 0, .const 1, .eq,
              .iff 0 0 [.constI64 73, .localSet 2, .localGet 2, .ret] [.unreachable]],
          .unreachable] }]
      exports := [{ name := boolBranchEntry.toString, funcIdx := 0 }] } }

def roundTripHosts : ResolvedHosts :=
  { hosts := [
    { key := .runtime (.box .uint64 .tobject), function := boxFn .uint64 .tobject },
    { key := .runtime (.allocCtor someInfo #[.tobject] .tobject),
      function := allocCtorFn someInfo #[.tobject] .tobject },
    { key := .runtime .getTag, function := getTagFn },
    { key := .runtime (.objectProj 0 .tobject), function := objectProjFn 0 },
    { key := .runtime (.unbox .uint64), function := unboxFn .uint64 }] }

def boolBranchHosts : ResolvedHosts := { hosts := [] }

open private firstDuplicateIndexed? from Fir.Wasm.Validate
open private noDuplicate from FirBlueprint.Targets.NatFragmentAcceptance

private theorem matchingRuntimeImports (rows : List RuntimeOp) (index : Nat) :
    let imports := rows.zipIdx index |>.map fun (op, i) => runtimeImport i op
    validateImportPrefix imports imports index = .ok () := by
  induction rows generalizing index with
  | nil => rfl
  | cons op rest ih =>
    have same : (runtimeImport index op == runtimeImport index op) = true := by
      let row := runtimeImport index op
      change ((row.key == row.key) && ((row.moduleName == row.moduleName) &&
        ((row.itemName == row.itemName) && ((row.signature == row.signature) &&
          ((none : Option ExternalTypes) == none))))) = true
      simp
    simp only [List.zipIdx_cons, List.map_cons, validateImportPrefix, same, ↓reduceIte]
    exact ih _

private theorem roundTripShape : validateModuleShape roundTripSymbolic = .ok () := by
  let m := roundTripSymbolic
  have ops : m.runtimeOperations = collectRuntimeOps m.functions := by cbv
  have order : (m.runtimeOperations == collectRuntimeOps m.functions) = true := by
    rw [← ops]
    simp
  have imports : m.imports.toList =
      m.runtimeOperations.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    apply List.ext_getElem <;> simp [m, roundTripSymbolic]
  have importPrefix : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList
      m.imports.toList 0 = .ok () := by
    change validateImportPrefix m.imports.toList m.imports.toList 0 = _
    rw [imports]
    exact matchingRuntimeImports _ _
  have uniqueImports : firstDuplicateIndexed? (m.imports.map (·.key)) = none := by
    apply noDuplicate
    rw [Array.toList_map, imports]
    simp [m, roundTripSymbolic, runtimeImport]
  have uniqueNames : firstDuplicateIndexed?
      (m.imports.map (fun row => (row.moduleName, row.itemName))) = none := by
    apply noDuplicate
    rw [Array.toList_map, imports]
    change [("fir", "box_0"), ("fir", "alloc_ctor_1"), ("fir", "get_tag_2"),
      ("fir", "oproj_3"), ("fir", "unbox_4")].Nodup
    decide +kernel
  change validateModuleShape m = _
  unfold validateModuleShape validateModuleShapeWithIndex
  dsimp only
  simp only [order, importPrefix, uniqueImports, uniqueNames, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  cbv

private theorem roundTripValidated : validateModule roundTripSymbolic = .ok () := by
  unfold validateModule
  dsimp only
  have shape := roundTripShape
  unfold validateModuleShape at shape
  rw [shape]
  cbv

private theorem roundTripAdapted : adapt roundTripSymbolic = .ok roundTripTarget := by
  rw [adapt, roundTripValidated]
  cbv

private theorem roundTripResolved : resolveHosts roundTripSymbolic = .ok roundTripHosts := by
  rw [resolveHosts, roundTripValidated]
  cbv

theorem roundTripCompilerAcceptance :
    CompilerAccepted roundTripProgram roundTripSymbolic roundTripTarget roundTripHosts :=
  ⟨roundTripLowered, roundTripValidated, roundTripAdapted, roundTripResolved⟩

theorem boolBranchCompilerAcceptance :
    CompilerAccepted boolBranchProgram boolBranchSymbolic boolBranchTarget boolBranchHosts := by
  refine ⟨boolBranchLowered, ?_, ?_, ?_⟩ <;> cbv

end Examples

namespace Counterexample

/-- The production lowerer admits the UInt8 scalar case lane. A direct UInt32
or UInt64 discriminator fails the support check before lowering. -/
theorem wideScalarCasesRejected (program : Fir.LeanIR.ImpureProgram)
    (locals : LocalKinds) (result : Option AbiKind) (cases : LCNF.Cases .impure)
    (width : findLocalKind? locals cases.discr = some .uint32 ∨
      findLocalKind? locals cases.discr = some .uint64) :
    supportedCode program locals result (.cases cases) = false := by
  rcases width with width | width <;>
    simp [supportedCode, supportedCodeWithJoins, width, supportedCaseDiscriminatorMode?]

open private FirBlueprint.Targets.ScalarFragment.Examples.param
  FirBlueprint.Targets.ScalarFragment.Examples.letBind
  FirBlueprint.Targets.ScalarFragment.Examples.declaration
  FirBlueprint.Targets.ScalarFragment.Examples.retainedParameterKind
  from FirBlueprint.Targets.ScalarFragmentLowering

open Examples (param letBind declaration retainedParameterKind)

private def taggedProjectionEntry : Name := .num .anonymous 5

private def taggedProjectionBody : LCNF.Code .impure :=
  letBind `boxed .tobject (.box LCNF.ImpureType.uint8 ⟨`input⟩) <|
  letBind `field .tobject (.oproj 0 ⟨`boxed⟩) <|
  .return ⟨`input⟩

private def taggedProjectionDecl : LCNF.Decl .impure :=
  declaration taggedProjectionEntry #[param `input .uint8] .uint8 taggedProjectionBody

private def taggedProjectionProgram : Fir.LeanIR.ImpureProgram :=
  ⟨#[taggedProjectionDecl]⟩

private theorem taggedProjectionRejected :
    lowerSupported taggedProjectionProgram =
      .error (.validation (.unsupportedCode taggedProjectionEntry)) := by
  let input := param `input .uint8
  have forwarded : fvarForwardedToErasedParameter taggedProjectionProgram input.fvarId
      taggedProjectionBody = false := by cbv
  have retained : erasedOnlyParameter taggedProjectionProgram taggedProjectionDecl input = false := by
    simp only [erasedOnlyParameter, show taggedProjectionDecl.value = .code taggedProjectionBody from rfl,
      forwarded, Bool.and_false]
  have kind : declarationParamKind? taggedProjectionProgram taggedProjectionDecl input =
      some .uint8 := retainedParameterKind rfl retained
  have params : addSupportedDeclarationParams? taggedProjectionProgram taggedProjectionDecl [] =
      some [(⟨`input⟩, .uint8)] := by
    unfold addSupportedDeclarationParams?
    rw [show taggedProjectionDecl.params = [input].toArray from rfl, List.foldlM_toArray]
    simp only [List.foldlM_cons, kind, show abiTypeKnown input.type = true from rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have rejected : validateSupportedDecl taggedProjectionProgram taggedProjectionDecl =
      .error (.unsupportedCode taggedProjectionEntry) := by
    simp only [validateSupportedDecl, show taggedProjectionDecl.value = .code taggedProjectionBody from rfl,
      supportedDecl, params]
    cbv
  have rejectedProgram : validateSupported taggedProjectionProgram =
      .error (.unsupportedCode taggedProjectionEntry) := by
    change forM [taggedProjectionDecl].toArray (validateSupportedDecl taggedProjectionProgram) = _
    rw [List.forM_toArray]
    simp [List.forM_cons, rejected, Bind.bind, Except.bind]
  rw [lowerSupported, rejectedProgram]
  rfl

/-- A UInt8 box has the declared object annotation and a refined tagged
representation. Projection from that local fails production admission. -/
theorem annotatedScalarProgramsNeedRepresentationChecks :
    ∃ (program : Fir.LeanIR.ImpureProgram) (entry : Name),
      ScalarProgram program entry ∧
        lowerSupported program = .error (.validation (.unsupportedCode entry)) :=
  ⟨taggedProjectionProgram, taggedProjectionEntry, by decide +kernel, taggedProjectionRejected⟩

end Counterexample

end FirBlueprint.Targets.ScalarFragment
