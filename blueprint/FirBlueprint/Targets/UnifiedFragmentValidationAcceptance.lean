import FirBlueprint.Targets.UnifiedFragmentShapeAcceptance
import FirBlueprint.Targets.UnifiedFragmentSymbolicAcceptance
import FirBlueprint.Targets.UnifiedFragmentExternalValues
import FirBlueprint.Targets.ScalarFragmentUniversalLowering

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Contracts.CoreFragment (isCodeDecl)
open private validateModuleShapeWithIndex validateFunctionWithIndex validateLazyCacheInitializers from Fir.Wasm.Validate
open private noDuplicate foldRuntimeIndex from FirBlueprint.Targets.NatFragmentAcceptance
open private FirBlueprint.Targets.CoreFragment.indexDeclarationLookup from FirBlueprint.Targets.CoreFragmentAcceptance
open private FirBlueprint.Targets.CoreFragment.arrayForM_ok from FirBlueprint.Targets.CoreFragmentLowering
open private FirBlueprint.Targets.ScalarFragment.scalarIndexedLocal from FirBlueprint.Targets.ScalarFragmentUniversalLowering
open private FirTalos.Concrete.arrayFind?_eq_some_of_findIdx?_eq_some FirTalos.Concrete.arrayFind?_eq_none_of_findIdx?_eq_none
  FirTalos.Concrete.functionFindIdx?_eq_some_of_namesNodup FirTalos.Concrete.declarationName_of_findDecl?
  FirTalos.Concrete.optionListMapM_length from FirTalos.ConcreteReuseCapacityCacheCorrectness

namespace FirBlueprint.Targets.UnifiedFragment

open private externalRows from FirBlueprint.Targets.UnifiedFragmentShapeAcceptance
open private externalKinds from FirBlueprint.Targets.UnifiedFragmentExternalValues
open private liveStack LabelsFit from FirBlueprint.Targets.UnifiedFragmentSymbolicAcceptance

private theorem corresponding {α β} {R : α → β → Prop} {xs ys} (rows : List.Forall₂ R xs ys)
    {x : α} (member : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction rows with
  | nil => cases member
  | cons h _ ih =>
    rcases List.mem_cons.mp member with rfl | m
    · exact ⟨_, .head _, h⟩
    · obtain ⟨y, mem, hy⟩ := ih m
      exact ⟨y, .tail _ mem, hy⟩

private theorem paramCount {program d ks} (ps : declarationParameterKinds? program d = some ks) :
    ks.toList.length = d.params.toList.length := by
  rw [declarationParameterKinds?, Array.mapM_eq_mapM_toList] at ps
  cases h : d.params.toList.mapM (declarationParamKind? program d) with
  | none => simp [h] at ps
  | some l =>
    obtain rfl : l.toArray = ks := by simpa [h] using ps
    simpa using FirTalos.Concrete.optionListMapM_length h

theorem UnifiedModule.namedSignature {program entry symbolic} (source : UnifiedProgram program entry)
    (mod : UnifiedModule program symbolic) (lowered : lowerSupported program = .ok symbolic)
    {name sig} (call : CallTyping program (.declaration name) sig) :
    symbolic.callSignature? (.declaration name) = some sig := by
  cases call with
  | @named _ d ks r found ps rs =>
    have lower := LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
    have mem := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
    have nm := FirTalos.Concrete.declarationName_of_findDecl? found
    cases val : d.value with
    | code code =>
      obtain ⟨i, fn, atIndex, ⟨row⟩⟩ := LoweredInternalDeclaration.exists_of_lower lower found val
      have idx := FirTalos.Concrete.functionFindIdx?_eq_some_of_namesNodup
        (LoweredInternalDeclaration.functionNamesNodup source.namesUnique lower) atIndex (row.sourceFunctionName.trans nm)
      have bound := FirTalos.Concrete.arrayFind?_eq_some_of_findIdx?_eq_some idx atIndex
      have absent := FirTalos.Concrete.arrayFind?_eq_none_of_findIdx?_eq_none
        (LoweredInternalDeclaration.findImportTarget?_eq_none source.namesUnique lower found val)
      have hygienic := declHygienic_binderNamesUnique
        (Array.all_eq_true'.mp source.supported.impureHygienic d (Array.mem_toList_iff.mp mem))
      simp only [declBinders, val] at hygienic
      have nodup : (d.params.toList.map (·.fvarId.name)).Nodup := by
        simpa [BinderNamesUnique, paramIds, List.Nodup, List.pairwise_map, Function.comp_def] using hygienic.left_of_append
      have params := row.sourceParameterBindings nodup ps
      have sigParams : fn.params.map Prod.snd = ks := by
        apply Array.toList_inj.mp
        simpa only [Array.toList_map, params, List.map_map, Function.comp_def] using
          List.map_snd_zip (paramCount ps).le
      have results := congrArg Function.results row.sourceFunctionEq
      have selected := row.resultsSelected
      rw [rs] at selected
      have sigResults : fn.results = #[r] := results.trans selected
      change symbolic.imports.find? (·.declaration? == some name) = none at absent
      simp [Module.callSignature?, absent, bound, Function.signature, sigParams, sigResults]
    | extern data =>
      obtain ⟨op, imp, natOp, emit, key, sig⟩ := unifiedExternalImport source mem val
      obtain ⟨exts, emitted, shape⟩ := mod.shape
      obtain ⟨e, inExts, eq⟩ := corresponding (externalRows source emitted)
        (List.mem_filter.mpr ⟨mem, by simp [isCodeDecl, val]⟩)
      obtain rfl := Except.ok.inj (eq.symm.trans emit)
      have inImports : e ∈ symbolic.imports := by
        have h := congrArg Fir.Wasm.Module.imports shape
        rw [h]
        exact Array.mem_append.mpr (.inr (Array.mem_toList_iff.mp inExts))
      have target : e.declaration? = some name := by simp [Import.declaration?, key, nm]
      cases hi : symbolic.imports.findIdx? (·.declaration? == some name) with
      | none =>
        have h := Array.findIdx?_eq_none_iff.mp hi e inImports
        simp [target] at h
      | some i =>
        have index : FirTalos.callIndex? symbolic (.declaration name) = some i := by
          simp [FirTalos.callIndex?, FirTalos.findImportTarget?, hi]
        obtain ⟨imp, row, atIndex⟩ := LoweredInternalDeclaration.externalImport_at_of_callIndex
          source.namesUnique lower found ⟨data, val⟩ index
        obtain rfl := Except.ok.inj (row.symm.trans emit)
        have bound := FirTalos.Concrete.arrayFind?_eq_some_of_findIdx?_eq_some hi atIndex
        have checked := source.declarations d mem
        rw [checkUnifiedDecl, Bool.and_eq_true] at checked
        have judge := checked.2
        cases ann : unifiedAbi? d.type with
        | none => simp [ann] at judge
        | some kind =>
          simp only [ann, Option.any_some, val, Bool.and_eq_true, beq_iff_eq] at judge
          have size := congrArg Array.size judge.2
          let operation : FirTalos.ExternalOperation := ⟨d.name, d.params.map (·.type), d.type, imp.signature⟩
          have matched : ExternalOperationMatchesDeclaration operation d :=
            ⟨rfl, rfl, rfl, by simpa [operation, sig] using size, (externalImport_metadata emit).2.2⟩
          obtain ⟨a, b, _⟩ := externalKinds source mem val natOp matched
          obtain rfl := Option.some.inj (a.symm.trans ps)
          obtain rfl := Option.some.inj (b.symm.trans rs)
          simp [Module.callSignature?, bound, sig]

theorem UnifiedModule.runtimeRow {program symbolic} (mod : UnifiedModule program symbolic)
    {fn op} (member : fn ∈ symbolic.functions) (used : op ∈ fn.body.flatMap runtimeCalls) :
    ∃ i, symbolic.imports[i]? = some (runtimeImport i op) := by
  obtain ⟨exts, _, shape⟩ := mod.shape
  have mem := mem_collectRuntimeOps member used
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
  rw [congrArg Fir.Wasm.Module.imports shape]
  refine ⟨i, ?_⟩
  change (_ ++ exts)[i]? = _
  rw [Array.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem UnifiedModule.validate {program entry symbolic} (source : UnifiedProgram program entry)
    (mod : UnifiedModule program symbolic) (lowered : lowerSupported program = .ok symbolic) :
    validateModule symbolic = .ok () := by
  obtain ⟨_, _, shape⟩ := mod.shape
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers shape
  have lazy : validateLazyCacheInitializers symbolic = .ok () := by
    simp [validateLazyCacheInitializers, Fir.Wasm.Module.lazyCacheInitializersValid, init, listAllUnique,
      pure, Except.pure]
  have shapeOk : validateModuleShapeWithIndex symbolic.checkIndex symbolic = .ok () := mod.validateShape source
  simp only [validateModule, shapeOk, lazy, Bind.bind, Except.bind]
  apply FirBlueprint.Targets.CoreFragment.arrayForM_ok
  intro fn member
  have facts := mod.functionsTyped fn (Array.mem_toList_iff.mpr member)
  obtain ⟨result, returns, typed⟩ := facts.stack
  let rows := fn.params ++ fn.locals
  let idx := rows.toList.foldl (fun map (id, kind) => map.insert id.name kind)
    (Std.HashMap.emptyWithCapacity rows.size)
  let ctx : CheckContext := {
    module := symbolic, function := fn, locals := rows.toList, localIndex? := some idx, index? := some symbolic.checkIndex }
  have calls : CallLookup program ctx fn.body := by
    constructor
    · intro name sig call
      exact (FirBlueprint.Targets.CoreFragment.indexDeclarationLookup ..).trans (mod.namedSignature source lowered call)
    · intro op used
      obtain ⟨i, found⟩ := mod.runtimeRow member used
      have indexed := foldRuntimeIndex symbolic.imports.toList
        (Std.HashSet.emptyWithCapacity symbolic.runtimeOperations.size) op
        (.inr ⟨_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩)
      change symbolic.checkIndex.callSignature? (.runtime op) = _
      simp only [CheckIndex.callSignature?, Module.checkIndex, ← Array.foldl_toList]
      exact ite_eq_left indexed
  obtain ⟨bs, checked, bound⟩ := typed.checked ctx (fun h => FirBlueprint.Targets.ScalarFragment.scalarIndexedLocal
    _ facts.localsUnique h _) calls returns true (by intro id h; cases h)
  obtain rfl : bs = [] := List.eq_nil_iff_forall_not_mem.mpr fun id h => nomatch bound id h
  have unique : (rows.map (·.fst)).toList.Nodup :=
    (by simpa only [Array.toList_map, List.map_map, Function.comp_def] using facts.localsUnique :
      ((rows.map (·.fst)).toList.map FVarId.name).Nodup).of_map _
  have labels := noDuplicate (collectLabels fn.body).toArray (by simpa using facts.labels)
  dsimp only [ctx, rows, idx, liveStack] at checked unique
  simp only [validateFunctionWithIndex, noDuplicate _ unique, labels, ← Array.foldl_toList, pure, Except.pure,
    Bind.bind, Except.bind]
  erw [checked]
  rfl

/-- Source admission suffices for lowering, full symbolic validation and executable host resolution. -/
theorem unifiedValidatedLowering {program entry} (source : UnifiedProgram program entry) :
    ∃ symbolic hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      resolveHosts symbolic = .ok hosts := by
  obtain ⟨symbolic, lowered, mod⟩ := unifiedLowering source
  have checked := mod.validate source lowered
  obtain ⟨hosts, resolved⟩ := mod.resolved checked
  exact ⟨symbolic, hosts, lowered, checked, resolved⟩

end FirBlueprint.Targets.UnifiedFragment
