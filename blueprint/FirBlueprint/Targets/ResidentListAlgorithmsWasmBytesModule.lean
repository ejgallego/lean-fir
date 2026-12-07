import FirBlueprint.Targets.CapturedRealAlgorithms
import FirBlueprint.Targets.BinaryRoundTripUnconditional
import FirBlueprint.Targets.ResidentBignumNatAddWasmBytesTransport
import FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesMemory

/-! Production linking, validation and adaptation for the
two captured recursive list exports. -/

namespace FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

open Lean Fir.Wasm Fir.Wasm.Emit
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.CapturedRealAlgorithms
open BinaryRoundTrip ResidentBignumNatAddWasmBytes

def Algorithm.entry : Algorithm → Name
  | .length => ``sourceRecursiveLength
  | .sum => ``sourceListSum

noncomputable def Algorithm.source : Algorithm → Fir.LeanIR.ImpureProgram
  | .length => capturedRecursiveLength
  | .sum => capturedListSum

def Algorithm.exports (a : Algorithm) : Array Name :=
  #[a.entry] ++ ResidentLinker.allocatorExports

/-- Install the helper families required by the captured immediate-list programs. -/
def Algorithm.policy (a : Algorithm) : ResidentLinker.Policy := {
  steps := #[.getTag, .readProjections, .allocator, .immediateNaturals, .releases,
    .numericAvailable]
  publicExports := some a.exports
  requireResidentMemory := true
  requireZeroImports := true
  requireNoRuntimeOperations := true }

def lengthPolicy : ResidentLinker.Policy := Algorithm.length.policy
def sumPolicy : ResidentLinker.Policy := Algorithm.sum.policy

open private validatePolicy availableCallSiteRewrites applyStepsPlanned checkPostconditions
  transform applySteps applyStep applyPersistentPlan requiresMaterializedBodies
  rewriteProbeName rewriteProbeLabel from Fir.Wasm.Emit.ResidentLinker
open private toString_eval moduleValidOfRows pruneGraph explore explore_correct callGraph mapLookup
  recollect callMap applySteps_append from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private spellingNatadd spellingNatsub spellingNatdecEq spellingNatdecLt spellingNatdecLe
  spellingIntofNat spellingIntdecLt spellingIntnatAbs spellingIntsub spellingIntadd
  spellingIntdecLe spellingIntnegSucc spellingIntneg spellingIntdecEq
  from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private validateLazyCacheInitializers from Fir.Wasm.Validate

attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity
attribute [local cbv_eval] toString_eval
  spellingNatadd spellingNatsub spellingNatdecEq spellingNatdecLt spellingNatdecLe
  spellingIntofNat spellingIntdecLt spellingIntnatAbs spellingIntsub spellingIntadd
  spellingIntdecLe spellingIntnegSucc spellingIntneg spellingIntdecEq
  Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashMap.getD_emptyWithCapacity Std.HashMap.getD_insert
  Std.HashMap.get?_emptyWithCapacity Std.HashMap.get?_insert
  Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.getElem?_insert
  Std.HashMap.contains_emptyWithCapacity Std.HashMap.contains_insert
  Std.HashMap.getElem?_insertIfNew Std.HashMap.contains_insertIfNew
  Std.HashSet.contains_emptyWithCapacity Std.HashSet.contains_insert

set_option maxRecDepth 8192
set_option pp.maxSteps 180
set_option maxHeartbeats 1500000
set_option cbv.maxSteps 2600000

section Quotation

-- Quotation provides witnesses, whose provenance is checked below by kernel reduction.
local instance : ToExpr Expr where
  toTypeExpr := mkConst ``Expr
  toExpr e := (Fir.Compiler.Lcnf.Structural.quoteExpr e).toOption.getD (.bvar 0)

deriving instance ToExpr for AbiKind
deriving instance ToExpr for Lean.Compiler.LCNF.CtorInfo
deriving instance ToExpr for Lean.Compiler.LCNF.LitValue
deriving instance ToExpr for Signature
deriving instance ToExpr for ExternalTypes
deriving instance ToExpr for RuntimeOp
deriving instance ToExpr for ImportKey
deriving instance ToExpr for Fir.Wasm.Import
deriving instance ToExpr for CallTarget
deriving instance ToExpr for Instruction
deriving instance ToExpr for Function
deriving instance ToExpr for MemoryDecl
deriving instance ToExpr for DataSegment
deriving instance ToExpr for GlobalInit
deriving instance ToExpr for GlobalDecl
deriving instance ToExpr for Fir.Wasm.Module

private def planTargets (module : Fir.Wasm.Module) : Array CallTarget :=
  let externalDeclarations := module.imports.filterMap (·.declaration?)
  let declarations := externalDeclarations.foldl
    (init := module.functions.map (·.name)) Fir.Wasm.addUnique
  module.runtimeOperations.map CallTarget.runtime ++ declarations.map CallTarget.declaration

private def planningView (module : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let probe : Function := {
    name := rewriteProbeName
    params := #[]
    results := #[]
    locals := #[]
    body := (planTargets module).toList.zipIdx.map fun (target, index) =>
      .block (rewriteProbeLabel index) [.call target] }
  let skeletons := module.functions.map fun function => { function with body := [] }
  { module with functions := skeletons.push probe }

private def commonSteps : List ResidentLinker.Step :=
  [.getTag, .readProjections, .allocator, .immediateNaturals, .releases]

private def quoteImage (entry : Name) (policy : ResidentLinker.Policy) (stage : Nat) :
    Lean.Elab.Tactic.TacticM Unit := do
  let program ← Fir.Compiler.Lcnf.Reify.readDefinition entry
  let .ok symbolic := lowerSupported program | throwError "could not lower list capture"
  let .ok linked := ResidentLinker.linkModule policy symbolic |
    throwError "could not link list capture"
  let rules := availableCallSiteRewrites policy.steps symbolic
  let functions := symbolic.functions.map (ResidentCallSite.refineFunctionLocals rules)
  let prepared := ResidentRelease.specializeCheckedDecrements { symbolic with functions }
  let .ok common := applySteps false commonSteps (planningView prepared) |
    throwError "could not compute the list plan's common helper families"
  let .ok numeric := applyStep false .numericAvailable common |
    throwError "could not compute the list plan's numeric helper families"
  let .ok unpruned := applyStepsPlanned policy.steps.toList #[] prepared |
    throwError "could not compute planned list image"
  (← Lean.Elab.Tactic.getMainGoal).assign (toExpr (#[symbolic, common, numeric, unpruned, linked][stage]!))

private noncomputable def lengthSymbolic : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedRecursiveLength lengthPolicy 0

private noncomputable def sumSymbolic : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedListSum sumPolicy 0

private noncomputable def lengthCommon : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedRecursiveLength lengthPolicy 1

private noncomputable def sumCommon : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedListSum sumPolicy 1

private noncomputable def lengthNumeric : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedRecursiveLength lengthPolicy 2

private noncomputable def sumNumeric : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedListSum sumPolicy 2

private noncomputable def lengthUnpruned : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedRecursiveLength lengthPolicy 3

private noncomputable def sumUnpruned : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedListSum sumPolicy 3

private noncomputable def lengthLinked : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedRecursiveLength lengthPolicy 4

private noncomputable def sumLinked : Fir.Wasm.Module := by
  run_tac quoteImage ``capturedListSum sumPolicy 4

end Quotation

noncomputable def Algorithm.symbolic : Algorithm → Fir.Wasm.Module
  | .length => lengthSymbolic
  | .sum => sumSymbolic

private noncomputable def Algorithm.common : Algorithm → Fir.Wasm.Module
  | .length => lengthCommon
  | .sum => sumCommon

private noncomputable def Algorithm.numeric : Algorithm → Fir.Wasm.Module
  | .length => lengthNumeric
  | .sum => sumNumeric

private noncomputable def Algorithm.unpruned : Algorithm → Fir.Wasm.Module
  | .length => lengthUnpruned
  | .sum => sumUnpruned

noncomputable def Algorithm.linked : Algorithm → Fir.Wasm.Module
  | .length => lengthLinked
  | .sum => sumLinked

theorem Algorithm.lowered (a : Algorithm) : lowerSupported a.source = .ok a.symbolic := by
  cases a <;> cbv

private theorem Algorithm.symbolicValid (a : Algorithm) : validateModule a.symbolic = .ok () := by
  have accepted : ∃ s t h, lowerSupported a.source = .ok s ∧ validateModule s = .ok () ∧
      FirTalos.adapt s = .ok t ∧ FirTalos.Concrete.resolveHosts s = .ok h := by
    cases a
    · exact capturedRecursiveLength_acceptance.2.2.2.2
    · exact capturedListSum_acceptance.2.2.2.2
  obtain ⟨s, _, _, lower, valid, _, _⟩ := accepted
  cases Except.ok.inj (lower.symm.trans a.lowered)
  exact valid

private noncomputable def Algorithm.prepared (a : Algorithm) : Fir.Wasm.Module :=
  ResidentRelease.specializeCheckedDecrements { a.symbolic with
    functions := a.symbolic.functions.map (ResidentCallSite.refineFunctionLocals
      (availableCallSiteRewrites a.policy.steps a.symbolic)) }

private theorem Algorithm.commonPlan (a : Algorithm) :
    applySteps false commonSteps (planningView a.prepared) = .ok a.common := by
  cases a <;> cbv

private theorem Algorithm.numericPlan (a : Algorithm) :
    applyStep false .numericAvailable a.common = .ok a.numeric := by
  cases a <;> cbv

private theorem Algorithm.planned (a : Algorithm) :
    applyStepsPlanned a.policy.steps.toList #[] a.prepared = .ok a.unpruned := by
  have stepped : applySteps false a.policy.steps.toList (planningView a.prepared) = .ok a.numeric := by
    have steps : a.policy.steps.toList = commonSteps ++ [.numericAvailable] := rfl
    simp only [steps, applySteps_append, a.commonPlan, Bind.bind, Except.bind]
    simp only [applySteps, a.numericPlan, Bind.bind, Except.bind, pure, Except.pure]
  have pending : applyStepsPlanned a.policy.steps.toList #[] a.prepared =
      applyPersistentPlan a.policy.steps a.prepared := by
    cases a <;> simp only [Algorithm.policy, applyStepsPlanned, requiresMaterializedBodies,
      Bool.false_eq_true, ↓reduceIte] <;> congr 1
  have nonempty : a.policy.steps.isEmpty = false := rfl
  have fresh : (a.prepared.functions.any (·.name == rewriteProbeName)) = false := by cases a <;> cbv
  rw [pending]
  simp only [applyPersistentPlan, nonempty, fresh, Bool.false_eq_true, ↓reduceIte]
  unfold planningView planTargets at stepped
  erw [stepped]
  simp only [Bind.bind, Except.bind]
  cases a <;> cbv

private noncomputable def Algorithm.reachable (a : Algorithm) : List Name :=
  (explore (callGraph a.unpruned.functions) 500 a.exports.toList []).getD []

private theorem Algorithm.pruned (a : Algorithm) :
    ResidentDeadCode.pruneToExports a.unpruned a.exports false = .ok a.linked := by
  have pub : ∀ n ∈ a.exports, a.unpruned.exports.contains n = true := by
    apply Array.all_eq_true'.mp
    cases a <;> cbv
  have roots : ∀ n ∈ a.exports, (callMap a.unpruned.functions).contains n = true := by
    intro n hn
    have all : a.exports.all (fun k => ((callGraph a.unpruned.functions).lookup k).isSome) = true := by
      cases a <;> cbv
    have found := Array.all_eq_true'.mp all n hn
    rw [← mapLookup a.unpruned.functions n, Option.isSome_map] at found
    simpa using found
  have visit : explore (callGraph a.unpruned.functions) 500 a.exports.toList [] =
      some a.reachable := by cases a <;> cbv
  have noImports : a.unpruned.imports = #[] := by cases a <;> rfl
  have noInits : a.unpruned.initializers = #[] := by cases a <;> rfl
  rw [pruneGraph _ _ _ noImports noInits pub roots
    (fun i v empty => explore_correct (callGraph a.unpruned.functions) 500 a.exports.toList []
      a.reachable (callMap a.unpruned.functions) i v empty (fun n _ => mapLookup _ n) visit)]
  cases a <;> cbv

private theorem validateRows (m : Fir.Wasm.Module) (rows : List Function)
    (each : ∀ f ∈ rows, validateFunction m f = .ok ()) :
    rows.forM (validateFunction m) = .ok () := by
  induction rows with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.forM_eq_forM, List.forM_cons, each f (List.mem_cons_self ..), Bind.bind, Except.bind]
    exact ih fun g h => each g (List.mem_cons_of_mem _ h)

theorem Algorithm.valid (a : Algorithm) : validateModule a.linked = .ok () := by
  refine moduleValidOfRows _ (by cases a <;> cbv) (by cases a <;> cbv)
    (validateRows _ _ ?_)
  intro f h
  cases a <;> simp only [Algorithm.linked, lengthLinked, sumLinked, List.toList_toArray,
    List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma => cbv

private theorem Algorithm.rulesValid (a : Algorithm) :
    ResidentCallSite.validateRewrites
      (availableCallSiteRewrites a.policy.steps a.symbolic) a.symbolic = .ok () := by
  cases a <;> cbv

private theorem Algorithm.preparedValid (a : Algorithm) : validateModule a.prepared = .ok () := by
  cases a <;> cbv

theorem Algorithm.linkedByProduction (a : Algorithm) :
    ResidentLinker.linkModule a.policy a.symbolic = .ok a.linked := by
  have policyOk : validatePolicy a.policy = .ok () := by cases a <;> cbv
  have releases : a.policy.steps.contains .releases = true := by cases a <;> cbv
  have planned : a.policy.validateEachStep = false := rfl
  have exports : a.policy.publicExports = some a.exports := rfl
  have post : checkPostconditions a.policy a.linked = .ok () := by
    simp only [checkPostconditions, a.valid]
    cases a <;> cbv
  have prepared : a.prepared = ResidentRelease.specializeCheckedDecrements { a.symbolic with
      functions := a.symbolic.functions.map (ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites a.policy.steps a.symbolic)) } := rfl
  unfold ResidentLinker.linkModule
  simp only [policyOk, a.symbolicValid, a.rulesValid, releases, ↓reduceIte, Bool.false_eq_true,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, planned, exports,
    ← prepared, a.preparedValid, a.planned, transform, a.pruned, post]

open Lean.Elab Lean.Elab.Tactic in
private def quotePhysical (capture : Name) (policy : ResidentLinker.Policy) : TacticM Unit := do
  let program ← Fir.Compiler.Lcnf.Reify.readDefinition capture
  let .ok symbolic := lowerSupported program | throwError "could not lower list capture"
  let .ok linked := ResidentLinker.linkModule policy symbolic | throwError "could not link list capture"
  let .ok result := FirTalos.adapt linked | throwError "could not adapt the resident list image"
  let term ← ofExcept <| Parser.runParserCategory (← getEnv) `term
    ((repr result.wasmModule).pretty 1000000)
  let witness ← Term.elabTermEnsuringType term (mkConst ``Wasm.Module)
  Term.synthesizeSyntheticMVarsNoPostponing
  (← getMainGoal).assign (← instantiateMVars witness)

private noncomputable def lengthPhysical : Wasm.Module := by
  run_tac quotePhysical ``capturedRecursiveLength lengthPolicy

private noncomputable def sumPhysical : Wasm.Module := by
  run_tac quotePhysical ``capturedListSum sumPolicy

noncomputable def Algorithm.physical : Algorithm → Wasm.Module
  | .length => lengthPhysical
  | .sum => sumPhysical

noncomputable def Algorithm.target (a : Algorithm) : FirTalos.AdaptedModule := {
  wasmModule := a.physical
  sourceMap := {
    functionOrigins := a.linked.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      a.linked.functions.map (FirTalos.FunctionOrigin.definition ·.name) } }

private theorem Algorithm.functionMap (a : Algorithm) :
    a.linked.functions.toList.mapM (FirTalos.function a.linked) = .ok a.physical.funcs := by
  cases a <;> cbv

theorem Algorithm.adapted (a : Algorithm) : FirTalos.adapt a.linked = .ok a.target := by
  have layout : ({
    funcs := a.physical.funcs
    imports := a.linked.imports.toList.map FirTalos.importDecl
    exports := a.linked.exports.toList.filterMap fun name =>
      (a.linked.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := a.linked.imports.size + index }
    memory := a.linked.memory.map fun mem =>
      { pagesMin := mem.pagesMin, pagesMax := mem.pagesMax,
        data := a.linked.dataSegments.toList.map FirTalos.dataSegment }
    memoryExports := a.linked.memory.toList.filterMap fun mem => mem.exportName.map fun name => (name, 0)
    globals := FirTalos.globalDecls a.linked } : Wasm.Module) = a.physical := by cases a <;> cbv
  have valid : a.physical.validate = .ok () := by cases a <;> cbv
  simp only [FirTalos.adapt, a.valid, a.functionMap,
    Bind.bind, Except.bind, pure, Except.pure, layout, valid]
  rfl

end FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
