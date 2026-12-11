import FirBlueprint.Targets.ResidentArrayWasmBytesModule

/-! Production lowering and resident linking for two dynamic ByteArray exports. -/

namespace FirBlueprint.Targets.ResidentByteArrayWasmBytes

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Emit
open LCNF.ImpureType (erased object tagged tobject uint8 usize)

open private param external bindValue arg validateEach
  from FirBlueprint.Targets.ResidentArrayWasmBytesModule

private def withByteArray (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  bindValue `empty object (.fap ``ByteArray.emptyWithCapacity #[arg `capacity]) <|
  bindValue `once object (.fap ``ByteArray.push #[arg `empty, arg `a]) <|
  bindValue `twice object (.fap ``ByteArray.push #[arg `once, arg `b]) tail

def sizeEntry : Name := `byteArraySize
def readEntry : Name := `byteArrayRead

private def sizeDecl : LCNF.Decl .impure :=
  { name := sizeEntry, params := #[param `capacity, param `a uint8, param `b uint8], type := tagged,
    inlineAttr? := none, levelParams := [], value := .code <| withByteArray <|
      bindValue `size tagged (.fap ``ByteArray.size #[arg `twice]) (.return ⟨`size⟩) }

private def readDecl : LCNF.Decl .impure :=
  { name := readEntry,
    params := #[param `capacity, param `a uint8, param `b uint8, param `index usize], type := uint8,
    inlineAttr? := none, levelParams := [], value := .code <| withByteArray <|
      bindValue `read uint8 (.fap ``ByteArray.uget #[arg `twice, arg `index, .erased]) (.return ⟨`read⟩) }

private def declarations : List (LCNF.Decl .impure) :=
  [sizeDecl, readDecl,
    external ``ByteArray.emptyWithCapacity #[param `capacity] object,
    external ``ByteArray.push #[param `array object, param `byte uint8] object,
    external ``ByteArray.size #[param `array object] tagged,
    external ``ByteArray.uget #[param `array object, param `index usize, param `proof erased] uint8]

/-- Two impure LCNF entries with runtime capacity, byte, and index operands. -/
def program : Fir.LeanIR.ImpureProgram := ⟨declarations.toArray⟩

def policy : ResidentLinker.Policy := {
  steps := #[.allocator, .numericAvailable, .byteArraysAvailable]
  publicExports := some #[sizeEntry, readEntry, ResidentAllocator.frontierName] }

open private toString_eval moduleValidOfRows from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private validateRows from FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesModule

attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity
attribute [local cbv_eval] toString_eval
  Std.HashMap.get?_emptyWithCapacity Std.HashMap.get?_insert
  Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.getElem?_insert Std.HashMap.getElem?_insertIfNew
  Std.HashMap.contains_emptyWithCapacity Std.HashMap.contains_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashSet.contains_insert

set_option maxRecDepth 8192
set_option pp.maxSteps 450
set_option maxHeartbeats 1500000
set_option cbv.maxSteps 2000000

private def lowerFixture : Lean.Elab.Tactic.TacticM Fir.Wasm.Module := do
  let .ok result := lowerSupported program | throwError "could not lower ByteArray fixture"
  return result

def symbolic : Fir.Wasm.Module := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (toExpr (← lowerFixture))

/-- The concrete image observed by evaluating the production linker.
Its validation and encoding are checked independently below. The private
partial rewrite in the resident ByteArray pass blocks a kernel proof of the
equation relating this image to `ResidentLinker.linkModule policy symbolic`. -/
def fixtureImage : Fir.Wasm.Module := by
  run_tac
    let .ok m := ResidentLinker.linkModule policy (← lowerFixture) |
      throwError "could not link resident ByteArray fixture"
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr m)

private theorem supported : validateSupported program = .ok () := by
  change declarations.toArray.forM (validateSupportedDecl program) = .ok ()
  rw [Array.forM_eq_forM, List.forM_toArray]
  apply validateEach
  intro decl member
  simp only [declarations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma => cbv

private theorem loweredFunctions :
    program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) =
      .ok symbolic.functions := by
  let emit := lowerDeclWithClosureCandidates program #[] none
  have size : emit sizeDecl = .ok (some symbolic.functions[0]!) := by
    dsimp only [emit]
    cbv
  have read : emit readDecl = .ok (some symbolic.functions[1]!) := by
    dsimp only [emit]
    cbv
  have externals : (declarations.drop 2).filterMapM emit = .ok [] := by
    dsimp only [emit]
    cbv
  change declarations.toArray.filterMapM emit = .ok symbolic.functions
  rw [List.filterMapM_toArray]
  change List.toArray <$> (sizeDecl :: readDecl :: declarations.drop 2).filterMapM emit = _
  simp only [List.filterMapM_cons, size, read, externals, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem symbolicOperations : collectRuntimeOps symbolic.functions = #[] := by
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, symbolic,
    List.foldl_cons, List.foldl_nil, collectRuntimeOpsFrom.collectInstruction]

theorem residentByteArrayLowering : lowerSupported program = .ok symbolic := by
  have noCaches : cachedDeclarationNames program = #[] := by cbv
  have imports : (program.decls.filterMapM (fun decl =>
      match decl.value with
      | .extern _ => do
        match externalImport decl with
        | .ok import_ => return some import_
        | .error error => throw (CompileError.abi error)
      | .code _ => pure none) : Except CompileError (Array Fir.Wasm.Import)) = .ok symbolic.imports := by
    cbv
  simp only [lowerSupported, supported, lower, lowerWithClosureTargetFilter, noCaches, Option.map_none,
    loweredFunctions, symbolicOperations, Array.all_empty,
    ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  erw [imports]
  have noDispatch : collectClosureDispatch #[] = #[] := by cbv
  have noDescriptors : collectClosureDescriptors #[] = #[] := by cbv
  have names : symbolic.functions.map (·.name) = symbolic.exports := by cbv
  simp only [Array.mapIdx_empty, Array.empty_append, noDispatch, noDescriptors, names]
  rfl

/-- The resident selector admits `uget` and leaves direct `get!` imports alone. -/
theorem residentByteArrayReadSelection :
    ResidentByteArray.externalDeclarations.contains ``ByteArray.uget = true ∧
    ResidentByteArray.externalDeclarations.contains ``ByteArray.get! = false := by
  constructor <;> cbv

theorem valid : validateModule fixtureImage = .ok () := by
  refine moduleValidOfRows _ (by cbv) (by cbv) (validateRows _ _ ?_)
  intro f h
  simp only [fixtureImage, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' rcases h with rfl | h
  all_goals as_aux_lemma => cbv

end FirBlueprint.Targets.ResidentByteArrayWasmBytes
