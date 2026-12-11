import FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesModule
import FirBlueprint.Targets.WasmBinaryDecoder

/-! Production Wasm bytes for dynamic Array allocation, mutation, and reads. -/

namespace FirBlueprint.Targets.ResidentArrayWasmBytes

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Emit
open LCNF.ImpureType (erased object tagged tobject)

private def param (id : Name) (ty : Expr := tobject) : LCNF.Param .impure :=
  { fvarId := ⟨id⟩, binderName := id, type := ty, borrow := false }

private def external (name : Name) (params : Array (LCNF.Param .impure)) (ty : Expr) :
    LCNF.Decl .impure :=
  { name, params, type := ty, inlineAttr? := none, levelParams := [], value := .extern { entries := [] } }

private def bindValue (id : Name) (ty : Expr) (value : LCNF.LetValue .impure)
    (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨id⟩, binderName := id, type := ty, value } tail

private def arg (id : Name) : LCNF.Arg .impure := .fvar ⟨id⟩

private def withArray (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  bindValue `empty object (.fap ``Array.emptyWithCapacity #[.erased, arg `capacity]) <|
  bindValue `once object (.fap ``Array.push #[.erased, arg `empty, arg `a]) <|
  bindValue `twice object (.fap ``Array.push #[.erased, arg `once, arg `b]) tail

def sizeEntry : Name := `arraySize
def readEntry : Name := `arrayRead

private def sizeDecl : LCNF.Decl .impure :=
  { name := sizeEntry, params := #[param `capacity, param `a, param `b], type := tagged,
    inlineAttr? := none, levelParams := [], value := .code <| withArray <|
      bindValue `size tagged (.fap ``Array.size #[.erased, arg `twice]) (.return ⟨`size⟩) }

private def readDecl : LCNF.Decl .impure :=
  { name := readEntry, params := #[param `capacity, param `a, param `b, param `index, param `fallback], type := tobject,
    inlineAttr? := none, levelParams := [], value := .code <| withArray <|
      bindValue `read tobject (.fap ``Array.get!Internal
        #[.erased, arg `fallback, arg `twice, arg `index]) (.return ⟨`read⟩) }

private def declarations : List (LCNF.Decl .impure) :=
  let ty := param `typeArg erased
  [sizeDecl, readDecl,
    external ``Array.emptyWithCapacity #[ty, param `capacity] object,
    external ``Array.push #[ty, param `array object, param `element] object,
    external ``Array.size #[ty, param `array object] tagged,
    external ``Array.get!Internal #[ty, param `fallback, param `array object, param `index] tobject]

/-- Two impure LCNF exports using the physical types expected by the resident linker. -/
def program : Fir.LeanIR.ImpureProgram := ⟨declarations.toArray⟩

private def commonSteps : List ResidentLinker.Step := [.allocator, .increments, .releases]

def policy : ResidentLinker.Policy := {
  steps := (commonSteps ++ [ResidentLinker.Step.numericAvailable, .arraysAvailable]).toArray
  publicExports := some #[sizeEntry, readEntry] }

open private validatePolicy availableCallSiteRewrites applyStepsPlanned checkPostconditions
  transform applySteps applyStep applyPersistentPlan requiresMaterializedBodies
  rewriteProbeName rewriteProbeLabel from Fir.Wasm.Emit.ResidentLinker
open private toString_eval moduleValidOfRows pruneGraph explore explore_correct callGraph mapLookup
  recollect callMap applySteps_append from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private planTargets planningView validateRows
  from FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesModule

open private spellingNatadd spellingNatsub spellingNatdecEq spellingNatdecLt spellingNatdecLe
  spellingIntofNat spellingIntdecLt spellingIntnatAbs spellingIntsub spellingIntadd
  spellingIntdecLe spellingIntnegSucc spellingIntneg spellingIntdecEq
  from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

attribute [local cbv_eval] spellingNatadd spellingNatsub spellingNatdecEq spellingNatdecLt
  spellingNatdecLe spellingIntofNat spellingIntdecLt spellingIntnatAbs spellingIntsub
  spellingIntadd spellingIntdecLe spellingIntnegSucc spellingIntneg spellingIntdecEq

-- Expose each step of the string searcher while preserving index proofs.
local macro "normalizeArraySpelling" : tactic =>
  `(tactic|
    (rw [String.replace, String.Slice.replace, ← Std.Iter.foldl_toList,
        String.Slice.Pattern.Model.ForwardStringSearcher.toSearcher_eq]
     simp (disch := decide) only [String.Slice.Pattern.ToForwardSearcher.toSearcher,
       String.Slice.Pattern.ForwardSliceSearcher.iter, dite_eq_left, dite_eq_right]
     repeat' (
       rw [Std.Iter.toList_eq_match_step]
       simp (disch := decide) only [Std.Iter.step_eq, Std.Iter.toIterM,
         Id.run_pure, Std.Shrink.inflate_deflate, Std.IterM.Step.toPure_yield,
         Std.IterM.Step.toPure_done, Std.PlausibleIterStep.yield, Std.PlausibleIterStep.done,
         Std.IterM.toIter_mk, String.Slice.posGT_eq_next, String.Slice.pos!_eq_pos,
         dite_eq_left, dite_eq_right, ite_eq_left, ite_eq_right, List.foldl_cons, List.foldl_nil]
       try (conv in (String.Slice.Pos.offset (String.Slice.Pos.next _ _)) => cbv))
     all_goals first | rfl | cbv))

@[local cbv_eval] private theorem spellingSize :
    "Array.size".replace "." "_" = "Array_size" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingGetBangInternalBorrowed :
    "Array.get!InternalBorrowed".replace "." "_" = "Array_get!InternalBorrowed" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingEmptyWithCapacity :
    "Array.emptyWithCapacity".replace "." "_" = "Array_emptyWithCapacity" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingMkEmpty :
    "Array.mkEmpty".replace "." "_" = "Array_mkEmpty" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingGetInternalBorrowed :
    "Array.getInternalBorrowed".replace "." "_" = "Array_getInternalBorrowed" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingPush :
    "Array.push".replace "." "_" = "Array_push" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingGetBangInternal :
    "Array.get!Internal".replace "." "_" = "Array_get!Internal" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingUsize :
    "Array.usize".replace "." "_" = "Array_usize" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingUgetBorrowed :
    "Array.ugetBorrowed".replace "." "_" = "Array_ugetBorrowed" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingUget :
    "Array.uget".replace "." "_" = "Array_uget" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingUset :
    "Array.uset".replace "." "_" = "Array_uset" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingReplicate :
    "Array.replicate".replace "." "_" = "Array_replicate" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingPop :
    "Array.pop".replace "." "_" = "Array_pop" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingGetInternal :
    "Array.getInternal".replace "." "_" = "Array_getInternal" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingSet :
    "Array.set".replace "." "_" = "Array_set" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingSetBang :
    "Array.set!".replace "." "_" = "Array_set!" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingSwap :
    "Array.swap".replace "." "_" = "Array_swap" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingMk :
    "Array.mk".replace "." "_" = "Array_mk" := by normalizeArraySpelling

@[local cbv_eval] private theorem spellingToList :
    "Array.toList".replace "." "_" = "Array_toList" := by normalizeArraySpelling

attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity
attribute [local cbv_eval] toString_eval
  Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashMap.getD_emptyWithCapacity Std.HashMap.getD_insert
  Std.HashMap.get?_emptyWithCapacity Std.HashMap.get?_insert
  Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.getElem?_insert
  Std.HashMap.contains_emptyWithCapacity Std.HashMap.contains_insert
  Std.HashMap.getElem?_insertIfNew
  Std.HashSet.contains_emptyWithCapacity Std.HashSet.contains_insert

set_option maxRecDepth 8192
set_option pp.maxSteps 450
set_option maxHeartbeats 1500000
set_option cbv.maxSteps 2000000

section Quotation

-- The generated witnesses are checked against the production operations below.
private def lowerFixture : Lean.Elab.Tactic.TacticM Fir.Wasm.Module := do
  let .ok result := lowerSupported program | throwError "could not lower Array fixture"
  return result

def symbolic : Fir.Wasm.Module := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (toExpr (← lowerFixture))

private def prepare (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  ResidentRelease.specializeCheckedDecrements { m with
    functions := m.functions.map (ResidentCallSite.refineFunctionLocals
      (availableCallSiteRewrites policy.steps m)) }

private def common : Fir.Wasm.Module := by
  run_tac
    let .ok m := applySteps false commonSteps (planningView (prepare (← lowerFixture))) |
      throwError "could not install common Array helpers"
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr m)

private def numeric : Fir.Wasm.Module := by
  run_tac
    let .ok m := applyStep false .numericAvailable common |
      throwError "could not install numeric Array helpers"
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr m)

private def plannedHelpers : Fir.Wasm.Module := by
  run_tac
    let .ok m := applyStep false .arraysAvailable numeric |
      throwError "could not install resident Array helpers"
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr m)

private def unpruned : Fir.Wasm.Module := by
  run_tac
    let .ok m := applyStepsPlanned policy.steps.toList #[] (prepare (← lowerFixture)) |
      throwError "could not build resident Array plan"
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr m)

def linked : Fir.Wasm.Module := by
  run_tac
    let .ok m := ResidentLinker.linkModule policy (← lowerFixture) |
      throwError "could not link resident Array fixture"
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr m)

end Quotation

private theorem validateEach {α ε : Type} {check : α → Except ε Unit} {rows : List α}
    (each : ∀ a ∈ rows, check a = .ok ()) : rows.forM check = .ok () := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forM_eq_forM, List.forM_cons, each a (List.mem_cons_self ..), Bind.bind, Except.bind]
    exact ih fun b member => each b (List.mem_cons_of_mem _ member)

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
    List.toList_toArray, List.foldl_cons, List.foldl_nil, collectRuntimeOpsFrom.collectInstruction]

theorem lowered : lowerSupported program = .ok symbolic := by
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
    loweredFunctions, symbolicOperations, Array.all_empty, Bool.true_eq,
    ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  erw [imports]
  have noDispatch : collectClosureDispatch #[] = #[] := by cbv
  have noDescriptors : collectClosureDescriptors #[] = #[] := by cbv
  have names : symbolic.functions.map (·.name) = symbolic.exports := by cbv
  simp only [Array.mapIdx_empty, Array.empty_append, noDispatch, noDescriptors, names] <;> rfl

open private validateModuleShapeWithIndex from Fir.Wasm.Validate

private theorem symbolicShape : validateModuleShape symbolic = .ok () := by
  simp only [validateModuleShape, validateModuleShapeWithIndex, symbolicOperations]
  cbv

private theorem symbolicValid : validateModule symbolic = .ok () := by
  refine moduleValidOfRows _ symbolicShape (by cbv) (validateRows _ _ ?_)
  intro f h
  simp only [symbolic, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> as_aux_lemma => cbv

open private emptyRefine from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

private theorem noRewrites :
    availableCallSiteRewrites policy.steps symbolic = #[] := by cbv

private theorem prepared : prepare symbolic = symbolic := by
  have unchanged : symbolic.functions.map (ResidentCallSite.refineFunctionLocals #[]) =
      symbolic.functions := by
    apply Array.map_id''
    intro f
    exact emptyRefine f
  simp only [prepare, noRewrites, unchanged]
  have released : symbolic.functions.map ResidentRelease.specializeCheckedDecrementFunction =
      symbolic.functions := by cbv
  have imports : symbolic.imports.filter (·.operation?.isNone) = symbolic.imports := by cbv
  simp only [ResidentRelease.specializeCheckedDecrements, released, symbolicOperations, imports,
    Array.mapIdx_empty, Array.empty_append] <;> rfl

private theorem commonPlan :
    applySteps false commonSteps (planningView (prepare symbolic)) = .ok common := by
  rw [prepared]
  cbv

private theorem numericPlan : applyStep false .numericAvailable common = .ok numeric := by cbv

private theorem arrayPlan : applyStep false .arraysAvailable numeric = .ok plannedHelpers := by cbv

private theorem unprunedOperations : collectRuntimeOps unpruned.functions = #[] := by
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, unpruned,
    List.toList_toArray, List.foldl_cons, List.foldl_nil, collectRuntimeOpsFrom.collectInstruction]

section

-- The restoration step inspects the two source headers and the probe. It
-- carries the generated helper rows through unchanged.
private def planFields : Fir.Wasm.Module := by
  run_tac
    let fields := { plannedHelpers with functions := #[] }
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr fields)

private def planCount : Nat := by
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (toExpr plannedHelpers.functions.size)

private def planHeaders : Array Function := by
  run_tac
    let headers := plannedHelpers.functions.extract 0 3
    (← Lean.Elab.Tactic.getMainGoal).assign (toExpr headers)

private def planRow (i : Nat) : Function := plannedHelpers.functions[i]?.getD default

private theorem planRows :
    plannedHelpers.functions = (Array.range planCount).map planRow := by
  have count : plannedHelpers.functions.size = planCount := rfl
  ext i h₁ h₂
  · simp [count]
  · simp only [Array.getElem_map, Array.getElem_range, planRow, Array.getElem?_eq_getElem h₁,
      Option.getD_some]

attribute [local cbv_opaque] collectRuntimeOps plannedHelpers planRow

@[local cbv_eval] private theorem planView :
    plannedHelpers = { planFields with functions := (Array.range planCount).map planRow } := by
  calc
    plannedHelpers = { planFields with functions := plannedHelpers.functions } := rfl
    _ = _ := congrArg (fun rows => { planFields with functions := rows }) planRows

@[local cbv_eval] private theorem planHeaderSize : planRow 0 = planHeaders[0]! := rfl
@[local cbv_eval] private theorem planHeaderRead : planRow 1 = planHeaders[1]! := rfl
@[local cbv_eval] private theorem planHeaderProbe : planRow 2 = planHeaders[2]! := rfl


private theorem planned :
    applyStepsPlanned policy.steps.toList #[] (prepare symbolic) = .ok unpruned := by
  have stepped : applySteps false policy.steps.toList (planningView (prepare symbolic)) =
      .ok plannedHelpers := by
    have steps : policy.steps.toList = commonSteps ++ [.numericAvailable, .arraysAvailable] := rfl
    simp only [steps, applySteps_append, commonPlan, Bind.bind, Except.bind]
    simp only [applySteps, numericPlan, arrayPlan, Bind.bind, Except.bind, pure, Except.pure]
  have pending : applyStepsPlanned policy.steps.toList #[] (prepare symbolic) =
      applyPersistentPlan policy.steps (prepare symbolic) := by
    rfl
  have nonempty : policy.steps.isEmpty = false := rfl
  have fresh : (symbolic.functions.any (·.name == rewriteProbeName)) = false := by cbv
  rw [pending, prepared]
  rw [prepared] at stepped
  simp only [applyPersistentPlan, nonempty, fresh, Bool.false_eq_true, ↓reduceIte]
  unfold planningView planTargets at stepped
  erw [stepped]
  simp only [Bind.bind, Except.bind]
  conv_lhs => cbv
  erw [unprunedOperations] <;> rfl

end

private def exports : Array Name := #[sizeEntry, readEntry]

private def reachable : List Name :=
  (explore (callGraph unpruned.functions) 100 exports.toList []).getD []

private theorem pruned : ResidentDeadCode.pruneToExports unpruned exports false = .ok linked := by
  have published : ∀ n ∈ exports, unpruned.exports.contains n = true :=
    Array.all_eq_true'.mp (by cbv)
  have roots : ∀ n ∈ exports, (callMap unpruned.functions).contains n = true := by
    intro n hn
    have all : exports.all (fun k => ((callGraph unpruned.functions).lookup k).isSome) = true := by cbv
    have found := Array.all_eq_true'.mp all n hn
    rw [← mapLookup unpruned.functions n, Option.isSome_map] at found
    simpa using found
  have visit : explore (callGraph unpruned.functions) 100 exports.toList [] = some reachable := by cbv
  rw [pruneGraph _ _ _ (by rfl) (by rfl) published roots
    (fun i v empty => explore_correct (callGraph unpruned.functions) 100 exports.toList []
      reachable (callMap unpruned.functions) i v empty (fun n _ => mapLookup _ n) visit)]
  cbv

theorem valid : validateModule linked = .ok () := by
  refine moduleValidOfRows _ (by cbv) (by cbv) (validateRows _ _ ?_)
  intro f h
  simp only [linked, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' rcases h with rfl | h
  all_goals as_aux_lemma => cbv

theorem linkedByProduction : ResidentLinker.linkModule policy symbolic = .ok linked := by
  have policyOk : validatePolicy policy = .ok () := by cbv
  have releases : policy.steps.contains .releases = true := by cbv
  have rulesValid : ResidentCallSite.validateRewrites
      (availableCallSiteRewrites policy.steps symbolic) symbolic = .ok () := by cbv
  have post : checkPostconditions policy linked = .ok () := by
    simp only [checkPostconditions, valid]
    cbv
  have debug : policy.validateEachStep = false := rfl
  have published : policy.publicExports = some exports := rfl
  have preparedValid : validateModule (prepare symbolic) = .ok () := by
    rw [prepared]
    exact symbolicValid
  have prepareEq : prepare symbolic = ResidentRelease.specializeCheckedDecrements { symbolic with
      functions := symbolic.functions.map (ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites policy.steps symbolic)) } := rfl
  unfold ResidentLinker.linkModule
  simp only [policyOk, symbolicValid, rulesValid, releases, ↓reduceIte, Bool.false_eq_true,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, debug, published,
    ← prepareEq, preparedValid, planned, transform, pruned, post]

end FirBlueprint.Targets.ResidentArrayWasmBytes
