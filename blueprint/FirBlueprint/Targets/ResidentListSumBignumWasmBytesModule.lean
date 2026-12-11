import FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

/-! Production linking of the captured list sum with arbitrary-precision arithmetic. -/

namespace FirBlueprint.Targets.ResidentListSumBignumWasmBytes

open Lean Fir.Wasm Fir.Wasm.Emit
open ResidentListAlgorithmsWasmBytes
open CapturedRealAlgorithms

-- Projection linking installs the resident memory declaration. Generate the
-- release helper before the allocator so the non-recycling leaf refinement
-- applies to the actual linked call.
private def commonSteps : List ResidentLinker.Step :=
  [.getTag, .readProjections, .releases, .allocator, .immediateNaturals]

def policy : ResidentLinker.Policy :=
  { sumPolicy with
    steps := (commonSteps ++ [ResidentLinker.Step.numericAvailable, .bigNumeric]).toArray }

open Fir.Wasm.Concrete
open FirBlueprint.Targets.BinaryRoundTrip
open FirBlueprint.Targets.ResidentBignumNatAddWasmBytes
open private validatePolicy availableCallSiteRewrites applyStepsPlanned checkPostconditions
  transform applySteps applyStep applyPersistentPlan requiresMaterializedBodies
  rewriteProbeName rewriteProbeLabel from Fir.Wasm.Emit.ResidentLinker
open private toString_eval moduleValidOfRows pruneGraph explore explore_correct callGraph callMap mapLookup
  applySteps_append spellingNatadd spellingNatsub spellingNatdecEq spellingNatdecLt
  spellingNatdecLe spellingIntofNat spellingIntdecLt spellingIntnatAbs spellingIntsub
  spellingIntadd spellingIntdecLe spellingIntnegSucc spellingIntneg spellingIntdecEq
  from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private planTargets planningView validateRows
  from FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesModule
open private IndexAgreement IndexAgreement.mk checkedFunctions functionRows cost_le_sum
  emitted_moduleChoices moduleChain assembleModule binarySections encodeValidated_sections
  decodeModule_encodeValidated_layout from FirBlueprint.Targets.BinaryRoundTrip
open private localLookup closedLookups closedFit controlFits controlsFit from
  FirBlueprint.Targets.BinaryRoundTripUnconditional
open private EncodeIndex.callTargets EncodeIndex.functionTargets buildEncodeIndex
  from Fir.Wasm.Emit.Binary
open private assembleExtra functionTerminalFits terminalFits_agrees from
  FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
open private Sections.memories from FirBlueprint.Targets.WasmBinaryDecoder

attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity
attribute [local cbv_eval] toString_eval controlFits.eq_def controlsFit.eq_def
  instructionByteBound.eq_def instructionsByteBound.eq_def
  spellingNatadd spellingNatsub spellingNatdecEq spellingNatdecLt spellingNatdecLe
  spellingIntofNat spellingIntdecLt spellingIntnatAbs spellingIntsub spellingIntadd
  spellingIntdecLe spellingIntnegSucc spellingIntneg spellingIntdecEq
  Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashMap.getD_emptyWithCapacity Std.HashMap.getD_insert
  Std.HashMap.get?_insert Std.HashMap.get?_emptyWithCapacity
  Std.HashMap.getElem?_insert Std.HashMap.getElem?_emptyWithCapacity
  Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity
  Std.HashMap.getElem?_insertIfNew Std.HashMap.contains_insertIfNew
  Std.HashSet.contains_insert Std.HashSet.contains_emptyWithCapacity

set_option maxRecDepth 8192
set_option pp.maxSteps 180
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 4000000

section Quotation

-- The witnesses are quoted for efficient checking. The production equations
-- below check their provenance independently of the quotation.
deriving instance ToExpr for AbiKind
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

private noncomputable def symbolic : Fir.Wasm.Module := Algorithm.sum.symbolic

private noncomputable def prepared : Fir.Wasm.Module :=
  ResidentRelease.specializeCheckedDecrements { symbolic with
    functions := symbolic.functions.map (ResidentCallSite.refineFunctionLocals
      (availableCallSiteRewrites policy.steps symbolic)) }

private def quoteImage (stage : Nat) : Lean.Elab.Tactic.TacticM Unit := do
  let program ← Fir.Compiler.Lcnf.Reify.readDefinition ``capturedListSum
  let .ok source := lowerSupported program | throwError "could not lower list sum"
  let .ok linked := ResidentLinker.linkModule policy source | throwError "could not link list sum"
  let rules := availableCallSiteRewrites policy.steps source
  let functions := source.functions.map (ResidentCallSite.refineFunctionLocals rules)
  let input := ResidentRelease.specializeCheckedDecrements { source with functions }
  let .ok common := applySteps false commonSteps (planningView input) |
    throwError "could not install common helpers"
  let .ok numeric := applyStep false .numericAvailable common |
    throwError "could not install numeric helpers"
  let .ok big := applyStep false .bigNumeric numeric |
    throwError "could not install arbitrary-precision helpers"
  let .ok unpruned := applyStepsPlanned policy.steps.toList #[] input |
    throwError "could not materialize linked functions"
  (← Lean.Elab.Tactic.getMainGoal).assign (toExpr (#[common, numeric, big, unpruned, linked][stage]!))

private noncomputable def common : Fir.Wasm.Module := by run_tac quoteImage 0
private noncomputable def numeric : Fir.Wasm.Module := by run_tac quoteImage 1
private noncomputable def big : Fir.Wasm.Module := by run_tac quoteImage 2
private noncomputable def unpruned : Fir.Wasm.Module := by run_tac quoteImage 3
noncomputable def linked : Fir.Wasm.Module := by run_tac quoteImage 4

open Lean.Elab Lean.Elab.Tactic in
noncomputable def physical : Wasm.Module := by
  run_tac
    let program ← Fir.Compiler.Lcnf.Reify.readDefinition ``capturedListSum
    let .ok source := lowerSupported program | throwError "could not lower list sum"
    let .ok linked := ResidentLinker.linkModule policy source | throwError "could not link list sum"
    let .ok result := FirTalos.adapt linked | throwError "could not adapt list sum"
    let term ← ofExcept <| Parser.runParserCategory (← getEnv) `term
      ((repr result.wasmModule).pretty 1000000)
    let witness ← Term.elabTermEnsuringType term (mkConst ``Wasm.Module)
    Term.synthesizeSyntheticMVarsNoPostponing
    (← getMainGoal).assign (← instantiateMVars witness)

end Quotation

theorem lowered : lowerSupported capturedListSum = .ok symbolic := Algorithm.sum.lowered

private theorem planned : applyStepsPlanned policy.steps.toList #[] prepared = .ok unpruned := by
  have commonOk : applySteps false commonSteps (planningView prepared) = .ok common := by cbv
  have numericOk : applyStep false .numericAvailable common = .ok numeric := by cbv
  have bigOk : applyStep false .bigNumeric numeric = .ok big := by cbv
  have steps : policy.steps.toList = commonSteps ++ [.numericAvailable, .bigNumeric] := rfl
  have stepped : applySteps false policy.steps.toList (planningView prepared) = .ok big := by
    rw [steps, applySteps_append, commonOk]
    simp only [applySteps, numericOk, bigOk, Bind.bind, Except.bind, pure, Except.pure]
  change applyPersistentPlan policy.steps prepared = .ok unpruned
  have nonempty : policy.steps.isEmpty = false := rfl
  have fresh : (prepared.functions.any (·.name == rewriteProbeName)) = false := by cbv
  simp only [applyPersistentPlan, nonempty, fresh, Bool.false_eq_true, ↓reduceIte]
  unfold planningView planTargets at stepped
  erw [stepped]
  simp only [Bind.bind, Except.bind]
  cbv

private noncomputable def reachable : List Name :=
  (explore (callGraph unpruned.functions) 500 Algorithm.sum.exports.toList []).getD []

private theorem pruned : ResidentDeadCode.pruneToExports unpruned Algorithm.sum.exports false =
    .ok linked := by
  have pub : ∀ n ∈ Algorithm.sum.exports, unpruned.exports.contains n = true := by
    apply Array.all_eq_true'.mp
    cbv
  have roots : ∀ n ∈ Algorithm.sum.exports, (callMap unpruned.functions).contains n = true := by
    intro n hn
    have all : Algorithm.sum.exports.all
        (fun k => ((callGraph unpruned.functions).lookup k).isSome) = true := by cbv
    have found := Array.all_eq_true'.mp all n hn
    rw [← mapLookup unpruned.functions n, Option.isSome_map] at found
    simpa using found
  have visit : explore (callGraph unpruned.functions) 500 Algorithm.sum.exports.toList [] =
      some reachable := by cbv
  rw [pruneGraph _ _ _ (by rfl) (by rfl) pub roots
    (fun i v empty => explore_correct (callGraph unpruned.functions) 500
      Algorithm.sum.exports.toList [] reachable (callMap unpruned.functions) i v empty
      (fun n _ => mapLookup _ n) visit)]
  cbv

theorem valid : validateModule linked = .ok () := by
  refine moduleValidOfRows _ (by cbv) (by cbv) (validateRows _ _ ?_)
  intro f h
  simp only [linked, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> as_aux_lemma => cbv

theorem linkedByProduction : ResidentLinker.linkModule policy symbolic = .ok linked := by
  have policyOk : validatePolicy policy = .ok () := by cbv
  obtain ⟨source, _, _, lower, sourceValid, _, _⟩ := capturedListSum_acceptance.2.2.2.2
  have symbolicOk : validateModule symbolic = .ok () :=
    Except.ok.inj (lower.symm.trans lowered) ▸ sourceValid
  have releases : policy.steps.contains .releases = true := by cbv
  have eachStep : policy.validateEachStep = false := rfl
  have exports : policy.publicExports = some Algorithm.sum.exports := rfl
  have rulesOk : ResidentCallSite.validateRewrites
      (availableCallSiteRewrites policy.steps symbolic) symbolic = .ok () := by cbv
  have preparedOk : validateModule prepared = .ok () := by cbv
  have post : checkPostconditions policy linked = .ok () := by
    simp only [checkPostconditions, valid]
    cbv
  have prep : prepared = ResidentRelease.specializeCheckedDecrements { symbolic with
      functions := symbolic.functions.map (ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites policy.steps symbolic)) } := rfl
  unfold ResidentLinker.linkModule
  simp only [policyOk, symbolicOk, rulesOk, releases, ↓reduceIte, Bool.false_eq_true,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, eachStep, exports,
    ← prep, preparedOk, planned, transform, pruned, post]

noncomputable def target : FirTalos.AdaptedModule := {
  wasmModule := physical
  sourceMap := { functionOrigins := linked.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
    linked.functions.map (FirTalos.FunctionOrigin.definition ·.name) } }

theorem adapted : FirTalos.adapt linked = .ok target := by
  have functionMap : linked.functions.toList.mapM (FirTalos.function linked) =
      .ok physical.funcs := by cbv
  have layout : ({
    funcs := physical.funcs
    imports := linked.imports.toList.map FirTalos.importDecl
    exports := linked.exports.toList.filterMap fun name =>
      (linked.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := linked.imports.size + index }
    memory := linked.memory.map fun mem =>
      { pagesMin := mem.pagesMin, pagesMax := mem.pagesMax,
        data := linked.dataSegments.toList.map FirTalos.dataSegment }
    memoryExports := linked.memory.toList.filterMap fun mem => mem.exportName.map fun name => (name, 0)
    globals := FirTalos.globalDecls linked } : Wasm.Module) = physical := by cbv
  have validPhysical : physical.validate = .ok () := by cbv
  simp only [FirTalos.adapt, valid, functionMap, Bind.bind, Except.bind, pure, Except.pure,
    layout, validPhysical]
  rfl

private theorem closed : linked.imports = #[] := rfl

private theorem lookups :
    (∀ t, (EncodeIndex.callTargets (buildEncodeIndex linked)).get? t =
      FirTalos.callIndex? linked t) ∧
    ∀ n, (EncodeIndex.functionTargets (buildEncodeIndex linked)).get? n =
      linked.functions.findIdx? (·.name == n) :=
  closedLookups linked closed (by apply of_decide_eq_true; cbv)

private theorem indices : ModuleIndexAgreement linked := by
  obtain ⟨calls, names⟩ := lookups
  constructor
  · intro fn _
    exact IndexAgreement.mk (localLookup fn) calls
  · intro n hn
    have allExports : linked.exports.toList.all
        (fun n => (linked.functions.findIdx? (·.name == n)).isSome) = true := by cbv
    obtain ⟨i, found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp allExports n hn)
    exact ⟨i, found, (names n).trans (by simpa only [closed, Array.size_empty, Nat.zero_add] using found)⟩

private theorem fits : ModuleInstructionsFit linked := by
  intro fn h
  have small : linked.functions.toList.all (fun fn =>
      decide (fn.params.size + fn.locals.size < 2 ^ 32) && controlsFit 0 fn.body) = true := by cbv
  have ⟨loc, safe⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp small fn h)
  exact closedFit linked fn closed (of_decide_eq_true loc) (by decide) lookups.1 safe

private theorem bounds : ModuleByteBounds linked := by
  constructor <;> as_aux_lemma => cbv

private theorem dataEmpty : linked.dataSegments = #[] := rfl

private theorem decodedExtra {bytes : ByteArray} {decoded : Wasm.Module}
    (encoded : encodeValidated linked = .ok bytes)
    (decodedOk : WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded) :
    decoded.extraMemories = [] := by
  obtain ⟨gs, mapped, _⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  obtain ⟨rs, fs, _, code, rows⟩ := functionRows linked _ gs mapped
    (checkedFunctions linked valid) indices.functions fits
    (fun f hf => Nat.lt_of_le_of_lt (by have := cost_le_sum functionByteBound hf; omega) bounds.code)
  have fields := emitted_moduleChoices linked rs indices fs code
  have chain := moduleChain linked rs indices bounds fs
    (fun r hr => ⟨(rows r hr).1, (rows r hr).2.1⟩)
  obtain ⟨expected, assembled, _, _, _, _⟩ := assembleModule linked rs fs (Or.inl dataEmpty)
  have enc := (encodeValidated_sections linked).trans (congrArg (Except.map _) fields)
  have dec := decodeModule_production _ _ _ _ _ enc fields chain assembled
  rw [Except.ok.inj (enc.symm.trans encoded), decodedOk] at dec
  cases Except.ok.inj dec
  apply assembleExtra _ _ assembled
  · simp [binarySections, closed]
  · change (linked.memory.toList.map _).length ≤ 1
    decide

/-- Production bytes for the bignum-linked capture and their decoded entry. -/
structure ProductionBinary (bytes : ByteArray) (decoded : Wasm.Module) : Prop where
  encoded : encodeValidated linked = .ok bytes
  header : bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]
  decodedOk : WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded
  closed : decoded.imports = []
  exported : decoded.findExport (``sourceListSum).toString = some 0
  agreement : CoreModuleAgreement physical decoded

theorem productionBinary : ∃ bytes decoded, ProductionBinary bytes decoded := by
  obtain ⟨bytes, decoded, encoded, header, dec, memory, imports, exports, length, rows⟩ :=
    decodeModule_encodeValidated_layout linked target valid adapted indices fits bounds
      (Or.inl dataEmpty)
  refine ⟨bytes, decoded, encoded, header, dec, imports.trans rfl, ?_, ?_⟩
  · unfold Wasm.Module.findExport
    rw [exports]
    cbv
  · refine ⟨imports.symm, memory.symm, (decodedExtra encoded dec).symm, length.symm, ?_⟩
    intro i g found
    obtain ⟨fn, prog, flow, symbol, instr, flowOk, body, decodedRow⟩ := rows i g found
    have core : physical.funcs.all (fun f => coreProgram f.body) = true := by cbv
    have rowFits : linked.functions.toList.all (functionTerminalFits linked) = true := by cbv
    have member : fn ∈ linked.functions.toList := List.mem_of_getElem? (by simpa using symbol)
    have padding := List.all_eq_true.mp rowFits fn member
    change functionTerminalFits linked fn = true at padding
    simp only [functionTerminalFits, instr, flowOk] at padding
    refine ⟨List.all_eq_true.mp core g (List.mem_of_getElem? found), _, decodedRow, rfl, rfl, rfl, ?_⟩
    rw [body]
    exact terminalFits_agrees padding

end FirBlueprint.Targets.ResidentListSumBignumWasmBytes
