import Fir.Compiler.LinkCoverage.Selection
import Fir.Compiler.LinkCoverage.ExtRuntimeLink
import Fir.Compiler.LinkCoverage.ExtFallback
import Fir.Compiler.LinkCoverage.ExternalFamily

/-!
# End-to-End External-Suite Linking & Binary Artifact Coverage

Composes `Plan1Ext`, `ExternalFamily.plan2_ok_of_ext_suite`,
`Batch2.helperTailCalls_ok_of_post_plan2`, `Validation.pruneToExports_ok_of_validated_closed`,
`ArrayCoverage.Bounds.reserve_installed`, and `EncodeCoverage` into
`linkModule_and_finalize_ok_of_ext_suite`, `link_ok_of_providers_accepted`, and
`compileBinaryArtifact_ok_of_providers_accepted`.
-/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

section GeneralPrivAliases

open Lean Elab Command in
local elab "open_priv_gen " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv_gen Fir.Compiler.LinkCoverage.FirstFailure Fir.Compiler.LinkCoverageGeneral.FirstFailure.probe_iff as probeFailure
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.array_filterMapM_mem as genArrayFilterMapMMem
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.StrictCacheGlobalsBacked as genStrictCache
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.strictCache_of_noGlobalAccess as genStrictCacheOfNoGlobal
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.strictCache_of_lower as genStrictCacheOfLower
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.strictCache_of_tailCall as genStrictCacheOfTailCall
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.strictCache_of_prepare as genStrictCacheOfPrepare
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.cacheGlobalsBacked_of_route as genCacheBackedOfRoute
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.route_fn_properties as genRouteFnProps
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.route_preserves_extra_metadata as genRoutePreservesExtra
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.freshEvaluator_disjoint as genFreshEvalDisj
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.coreLinkableModule_of_prepare as genCoreLinkableOfPrepare
open_priv_gen Fir.Compiler.LinkCoverage.General Fir.Compiler.LinkCoverageGeneral.binaryName_disjoint_all as genBinaryNameDisjointAll

end GeneralPrivAliases

/-! ## Section 4: Full Pipeline (`linkModule`, `ResidentPanicReport.link`, `compileBinaryArtifact`) -/

private theorem ext_body_eq_of_remap_noGlobal {inits newMap cgc newCgc body body'}
    (h : List.mapM (remapInstruction inits newMap cgc newCgc) body = .ok body')
    (hNo : body.all noGlobalAccessBool = true) : body = body' :=
  Except.ok.inj ((remapInstrs_id_of_noGlobalAccess inits newMap cgc newCgc body hNo).symm.trans h)

private theorem ext_body_eq_of_remap_mapGlobals {inits newMap cgc newCgc fg gg body body'}
    (h : List.mapM (remapInstruction inits newMap cgc newCgc) (mapInstrsGlobals fg body) = .ok body')
    (hSh : ∀ k, cgc ≤ fg k ∧ gg k = newCgc + (fg k - cgc)) :
    mapInstrsGlobals gg body = body' :=
  Except.ok.inj ((remapInstrs_of_mapGlobals_ge inits newMap cgc newCgc fg gg hSh body).symm.trans h)

private theorem ext_remapAllocFind_of_pruned
    (m5 pruned : Fir.Wasm.Module) (kept : Std.HashSet Name) (newMap : Std.HashMap Name Nat)
    (hPrFnsSz : pruned.functions.size = (m5.functions.filter (fun f => kept.contains f.name)).size)
    (hPrFnsAt : ∀ i (h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size) (h2 : i < pruned.functions.size),
      pruned.functions[i].name = (m5.functions.filter (fun f => kept.contains f.name))[i].name ∧
      pruned.functions[i].params = (m5.functions.filter (fun f => kept.contains f.name))[i].params ∧
      pruned.functions[i].results = (m5.functions.filter (fun f => kept.contains f.name))[i].results ∧
      pruned.functions[i].locals = (m5.functions.filter (fun f => kept.contains f.name))[i].locals ∧
      (m5.functions.filter (fun f => kept.contains f.name))[i].body.mapM
        (remapInstruction m5.initializers newMap m5.cacheGlobalCount
          (2 * (m5.initializers.filter kept.contains).size)) = .ok pruned.functions[i].body)
    (hPrFnNd : (pruned.functions.map (·.name)).toList.Nodup)
    (hM5FnNd : (m5.functions.map (·.name)).toList.Nodup)
    (hPrCKEq : pruned.cacheGlobalKinds.size = 2 * (m5.initializers.filter kept.contains).size)
    (f0 f5 fPr : Function) (fg gg : Nat → Nat)
    (hF5 : f5 ∈ m5.functions.toList)
    (hN5 : f5.name = f0.name) (hNP : fPr.name = f0.name)
    (hP5 : f5.params = f0.params) (hPP : fPr.params = f0.params)
    (hR5 : f5.results = f0.results) (hRP : fPr.results = f0.results)
    (hL5 : f5.locals = f0.locals) (hLP : fPr.locals = f0.locals)
    (hB5 : f5.body = mapInstrsGlobals fg f0.body)
    (hBP : fPr.body = mapInstrsGlobals gg f0.body)
    (hSh : ∀ k, m5.cacheGlobalCount ≤ fg k ∧ gg k = pruned.cacheGlobalKinds.size + (fg k - m5.cacheGlobalCount)) :
    (∀ g, pruned.functions.find? (·.name == f0.name) = some g → g = fPr) ∧
    (f0.name ∈ kept → pruned.functions.find? (·.name == f0.name) = some fPr) := by
  have hUniqM5 : ∀ x ∈ m5.functions.toList, x.name = f0.name → x = f5 := by
    intro x hx hXNm
    obtain ⟨ix, hix, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx)
    obtain ⟨i5, hi5, hAt5⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hF5)
    by_cases hEq : ix = i5
    · subst hEq; exact hAt5
    · have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hM5FnNd)
      rcases Nat.lt_or_gt_of_ne hEq with hLt | hGt
      · have hNe := hPw ix i5 (by simpa using hix) (by simpa using hi5) hLt
        simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hNe
        exact absurd (hXNm.trans (hAt5 ▸ hN5).symm) hNe
      · have hNe := hPw i5 ix (by simpa using hi5) (by simpa using hix) hGt
        simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hNe
        exact absurd ((hAt5 ▸ hN5).trans hXNm.symm) hNe
  have hEqOfMem : ∀ g ∈ pruned.functions.toList, g.name = f0.name → g = fPr := by
    intro g hg hGNm
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hg)
    have h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size := hPrFnsSz ▸ hi
    have hAt := hPrFnsAt i h1 hi
    have hOrig5 : (m5.functions.filter (fun f => kept.contains f.name))[i] ∈ m5.functions.toList := by
      have hM := Array.getElem_mem_toList h1; rw [Array.toList_filter, List.mem_filter] at hM; exact hM.1
    have hOrigEq : (m5.functions.filter (fun f => kept.contains f.name))[i] = f5 :=
      hUniqM5 _ hOrig5 (hAt.1.symm.trans hGNm)
    have hRemap := hAt.2.2.2.2
    have hOP := hAt.2.1; have hOR := hAt.2.2.1; have hOL := hAt.2.2.2.1
    rw [hOrigEq] at hRemap hOP hOR hOL
    have hBodyEq : fPr.body = pruned.functions[i].body :=
      hBP.trans (ext_body_eq_of_remap_mapGlobals (hB5 ▸ hRemap) (by rw [← hPrCKEq]; exact hSh))
    generalize hG : pruned.functions[i] = g0 at hGNm hOP hOR hOL hBodyEq ⊢
    cases g0; cases fPr; dsimp only at hGNm hNP hOP hP5 hPP hOR hR5 hRP hOL hL5 hLP hBodyEq
    congr 1
    · exact hGNm.trans hNP.symm
    · exact hOP.trans (hP5.trans hPP.symm)
    · exact hOR.trans (hR5.trans hRP.symm)
    · exact hOL.trans (hL5.trans hLP.symm)
    · exact hBodyEq.symm
  refine ⟨fun g hg => ?_, fun hK => ?_⟩
  · rw [← Array.find?_toList] at hg
    exact hEqOfMem g (List.mem_of_find?_eq_some hg) (beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == f0.name) hg))
  · have hInFilt : f5 ∈ (m5.functions.filter (fun f => kept.contains f.name)).toList := by
      rw [Array.toList_filter, List.mem_filter]; exact ⟨hF5, by rw [hN5]; exact Std.HashSet.contains_iff_mem.mpr hK⟩
    obtain ⟨idx, hIdx, hAtF⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInFilt)
    have hIdxP : idx < pruned.functions.size := hPrFnsSz.symm ▸ hIdx
    have hAtP := hPrFnsAt idx hIdx hIdxP
    have hGEq : pruned.functions[idx] = fPr := hEqOfMem pruned.functions[idx] (Array.getElem_mem_toList hIdxP) (by rw [hAtP.1, hAtF, hN5])
    rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hNP], idx, by simpa using hIdxP, by simp [hGEq], fun j hj => ?_⟩
    have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hPrFnNd)
    have hNe := hPw j idx (by simpa using (Nat.lt_trans hj (by simpa using hIdxP))) (by simpa using hIdxP) hj
    simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hNe
    rw [hGEq, hNP] at hNe; simp [beq_false_of_ne hNe]

private def ExtRewindInM5 (m5 pruned : Fir.Wasm.Module) (frontPos : Nat) : Option Nat → Prop
  | none => ResidentAllocator.rewindFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList
  | some floorPos =>
      floorPos < pruned.globals.size ∧ floorPos ≠ frontPos ∧
      pruned.globals[floorPos]? = some rprHeapStartGlobal ∧
      ResidentAllocator.cacheAwareRewindFunction (m5.cacheGlobalCount + frontPos)
        (m5.cacheGlobalCount + floorPos) ∈ m5.functions.toList

private theorem ext_panicReport_floor_facts :
    floorReportDescriptor.finish < UInt32.size ∧
    (ResidentPanicReport.appendFunction floorReportDescriptor).body.all noRuntimeOpBool = true ∧
    (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).body.all noRuntimeOpBool = true ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor).body.all noRuntimeOpBool = true ∧
    (TailCall.rewriteFunction (ResidentPanicReport.appendBoundsFunction floorReportDescriptor)).1 =
      ResidentPanicReport.appendBoundsFunction floorReportDescriptor ∧
    (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).body.all noGlobalAccessBool = true ∧
    (ResidentPanicReport.appendFunction floorReportDescriptor).name ≠ ResidentAllocator.rewindName ∧
    (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).name ≠ ResidentAllocator.rewindName ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor).name ≠ ResidentAllocator.rewindName ∧
    functionCalls (ResidentPanicReport.appendFunction floorReportDescriptor) [] = [] ∧
    functionCalls (ResidentPanicReport.appendBoundsFunction floorReportDescriptor) [] = [] ∧
    functionCalls (ResidentPanicReport.resetFunction floorReportDescriptor) [] = [] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold TailCall.rewriteFunction
  have hF : tcContainsDirectSelf (ResidentPanicReport.appendBoundsFunction floorReportDescriptor)
      (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).body = false := by decide +kernel
  simp [hF]

namespace ArrayCoverage.Bounds

private abbrev writer := ResidentPanicReport.appendBoundsFunction floorReportDescriptor

private theorem writer_ok (m : Fir.Wasm.Module) (mem : m.memory.isSome = true) :
    validateFunctionWithIndex m.checkIndex m writer = .ok () :=
  validateFunction_of_normRemap_none id coreMemRefModule m writer writer
    (by decide +kernel) (by decide +kernel) rfl rfl rfl (fun _ => mem)
    (fun idx k hG => False.elim (coreMemRefModule_no_globs idx k hG))
    (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
    (by decide +kernel)

private theorem installed_cache (m n : Fir.Wasm.Module)
    (facts : ModuleShapeFacts m) (inits : n.initializers = m.initializers)
    (source : ∀ t, m.callSignature? t = m.checkIndex.callSignature? t)
    (dest : ∀ t, n.callSignature? t = n.checkIndex.callSignature? t)
    (calls : ∀ t sig, m.checkIndex.callSignature? t = some sig →
      n.checkIndex.callSignature? t = some sig) : n.cacheGlobalKinds = m.cacheGlobalKinds := by
  rw [cacheGlobalKinds_eq_foldl, cacheGlobalKinds_eq_foldl, inits]
  generalize h : m.initializers.toList = xs
  have sub : ∀ a ∈ xs, a ∈ m.initializers.toList := by rw [h]; simp
  clear h
  generalize (#[] : Array AbiKind) = acc
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨sig, hs, _, _⟩ := facts.initializersValid x (sub x List.mem_cons_self)
    have hn := (dest _).trans (calls _ _ hs)
    have hm := (source _).trans hs
    simp only [List.foldl_cons, hn, hm]
    exact ih (fun a ha => sub a (List.mem_cons_of_mem _ ha)) _

/-- After pruning, all retained calls resolve internally. Installing the reporting
forms preserves every signature and gives the new call a fresh, validated target. -/
private theorem extend_ok (m : Fir.Wasm.Module) (valid : validateModule m = .ok ())
    (noImp : m.imports = #[]) (noRt : m.runtimeOperations = #[])
    (mem : m.memory = some ResidentRuntime.residentMemory)
    (absent : ResidentPanicReport.appendBoundsName ∉ (m.functions.map (·.name)).toList) :
    let n := { m with functions := (m.functions.map replace).push writer }
    validateModule n = .ok () ∧ n.cacheGlobalKinds = m.cacheGlobalKinds := by
  intro n
  have facts := (moduleShapeFacts_iff _).mp (ecValidateModuleParts valid).1
  have names : n.functions.map (·.name) = (m.functions.map (·.name)).push ResidentPanicReport.appendBoundsName := by
    simp only [n, Array.map_push, Array.map_map, Function.comp_def, (replace_spec _).1]; rfl
  have nd := firstDuplicateIndexed?_none_nodup _ facts.fnNamesNodup
  have nd' : (n.functions.map (·.name)).toList.Nodup := by
    rw [names, Array.toList_push, List.nodup_append]
    exact ⟨nd, by simp, by intro x hx y hy he; rw [List.mem_singleton.mp hy] at he; exact absent (he ▸ hx)⟩
  have rt : n.runtimeOperations = #[] := noRt
  have im : n.imports = #[] := noImp
  obtain ⟨hr, hd, hc⟩ := checkIndex_eq_of_runtimeImports m (by simp [noImp, noRt]) nd
  obtain ⟨nr, dd, dc⟩ := checkIndex_eq_of_runtimeImports n (by simp [im, rt]) nd'
  have ofMem := declSig_of_mem_nodup n dd nd'
  have calls : ∀ t sig, m.checkIndex.callSignature? t = some sig →
      n.checkIndex.callSignature? t = some sig := by
    intro t sig h
    cases t with
    | runtime op => simp [hr, noRt] at h
    | declaration d =>
      rw [hd, ← Array.find?_toList] at h
      cases he : m.functions.toList.find? (·.name == d) with
      | none => rw [he] at h; cases h
      | some f =>
        rw [he] at h; cases Option.some.inj h
        have hp := List.find?_some he
        have nm : f.name = d := beq_iff_eq.mp hp
        have hn := ofMem (replace f) (by
          change replace f ∈ ((m.functions.map replace).push writer).toList
          rw [Array.toList_push, Array.toList_map]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨f, List.mem_of_find?_eq_some he, rfl⟩))
        rw [(replace_spec f).1, (replace_spec f).2.1, nm] at hn
        exact hn
  have cache := installed_cache m n facts rfl hc dc calls
  have glob : m.globalKinds = n.globalKinds := by rw [Module.globalKinds, Module.globalKinds, cache]
  have write := ofMem writer (by simp [n])
  have hw : writer.name = ResidentPanicReport.appendBoundsName ∧
      writer.signature = ⟨#[], #[]⟩ := by
    simp [writer, ResidentPanicReport.appendBoundsFunction, Function.signature]
  rw [hw.1, hw.2] at write
  have fns : ∀ fn ∈ n.functions.toList, validateFunctionWithIndex n.checkIndex n fn = .ok () := by
    intro f hf
    change f ∈ ((m.functions.map replace).push writer).toList at hf
    rw [Array.toList_push, Array.toList_map, List.mem_append, List.mem_singleton] at hf
    rcases hf with h | rfl
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      exact validate_replacement m n g (validateFunction_ok_of_validateModule m g valid hg)
        (fun h => h) glob calls (fun _ => write)
    · exact writer_ok n (show m.memory.isSome = true by simp [mem])
  have noCalls : collectRuntimeOps n.functions = #[] := by
    apply collectRuntimeOps_empty_of_noRuntimeOp
    intro f hf
    obtain ⟨flow, check⟩ := checkInstructions_ok_of_validateFunction n f (fns f hf)
    have no : ∀ op, (validationContext n.checkIndex n f).callSignature? (.runtime op) = none :=
      fun op => (nr op).trans (by simp [rt])
    exact (checkInstructions_noRuntimeOp_and_calls_valid no check).1
  have shape : validateModuleShapeWithIndex n.checkIndex n = .ok () := by
    apply (moduleShapeFacts_iff n).mpr
    refine ⟨firstDuplicateIndexed?_none_of_nodup_poly _ nd', facts.closureDispatchNodup,
      facts.closureDescriptorsNodup, facts.rtOpsClosures,
      runtimeOperationsValid_of_cover _ _ _ _ (by simp [rt, noCalls, runtimeOperationsCover]),
      facts.rtOpsValid, facts.importPrefixValid, facts.importKeysNodup, facts.importNamesNodup,
      firstDuplicateIndexed?_none_of_nodup_poly _ (by simpa [im] using nd'),
      facts.exportsNodup, ?_, facts.noDataWithoutMem, facts.memValid, facts.initializersNodup,
      ?_, facts.globalsValid⟩
    · intro e he; rw [names, Array.toList_push]
      exact List.mem_append_left _ (facts.exportsInFns e he)
    · intro x hx
      obtain ⟨sig, h, p, r⟩ := facts.initializersValid x hx
      exact ⟨sig, calls _ _ h, p, r⟩
  have init : validateLazyCacheInitializers n = .ok () := by
    have old := lazyCacheInitializersValid_of_validateModule valid
    have ok : n.lazyCacheInitializersValid = true := by
      unfold Module.lazyCacheInitializersValid at old ⊢
      simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at old ⊢
      refine ⟨old.1, fun x hx => ?_⟩
      obtain ⟨sig, h, p, r⟩ := facts.initializersValid x (Array.mem_toList_iff.mpr hx)
      simp [dc, calls _ _ h, p, r]
    unfold validateLazyCacheInitializers; simp [ok, pure, Except.pure]
  refine ⟨?_, cache⟩
  unfold validateModule
  simp only [Bind.bind, Except.bind, shape, init]
  have fold : ∀ xs : List Function,
      (∀ fn ∈ xs, validateFunctionWithIndex n.checkIndex n fn = .ok ()) →
      xs.foldlM (fun _ fn => validateFunctionWithIndex n.checkIndex n fn) PUnit.unit = .ok PUnit.unit := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a xs ih =>
      intro ok; rw [List.foldlM_cons, ok a List.mem_cons_self]
      exact ih fun b hb => ok b (List.mem_cons_of_mem _ hb)
  simpa [Array.forM, Array.foldlM_toList] using fold n.functions.toList fns

theorem install_ok (m : Fir.Wasm.Module) (valid : validateModule m = .ok ())
    (noImp : m.imports = #[]) (noRt : m.runtimeOperations = #[])
    (mem : m.memory = some ResidentRuntime.residentMemory)
    (absent : ResidentPanicReport.appendBoundsName ∉ (m.functions.map (·.name)).toList) :
    let n := ResidentPanicReport.installBounds floorReportDescriptor m
    validateModule n = .ok () ∧ n.cacheGlobalKinds = m.cacheGlobalKinds := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split
  · exact ⟨valid, rfl⟩
  · exact extend_ok m valid noImp noRt mem absent


private theorem allocator_lookup (m : Fir.Wasm.Module) (name : Name)
    (core : 1 ≤ coreFamilyOfName name) :
    (ResidentPanicReport.installBounds floorReportDescriptor m).functions.find? (·.name == name) =
      m.functions.find? (·.name == name) := by
  have disj : ∀ f ∈ (ResidentArray.boundsFunctions none).toList, f.name ≠ name := by
    intro f hf eq
    have zero := beq_iff_eq.mp (List.all_eq_true.mp coreFamilyOfName_zero_specials.2.2.2.2.2.1 f hf)
    rw [eq] at zero; omega
  have wr : writer.name ≠ name := by
    have z : coreFamilyOfName writer.name = 0 := by decide +kernel
    intro eq; rw [eq] at z; omega
  obtain ⟨extra, hx, he⟩ := functions floorReportDescriptor m
  rw [he, ← Array.find?_toList, ← Array.find?_toList, Array.toList_append, Array.toList_map]
  have no : extra.toList.find? (·.name == name) = none := by
    rcases hx with rfl | rfl
    · rfl
    · change [writer].find? (·.name == name) = none
      simp [wr]
  generalize m.functions.toList = xs
  induction xs with
  | nil => exact no
  | cons f xs ih =>
    rw [List.map_cons, List.cons_append, List.find?_cons, List.find?_cons, (replace_spec f).1]
    split
    · rename_i h
      have unchanged : replace f = f :=
        ((replace_spec f).2.2.resolve_right (fun hs => disj f hs.1 (beq_iff_eq.mp h))).1
      rw [unchanged]
    · exact ih

theorem reserve_installed
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoRt : m.runtimeOperations = #[])
    (hMem : m.memory = some ResidentRuntime.residentMemory)
    (hData : m.dataSegments = #[])
    (hFinish : floorReportDescriptor.finish < UInt32.size)
    (hResetExp : ResidentPanicReport.resetName ∈ m.exports.toList)
    (hReportFns : ∀ f ∈ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toList,
      ∀ c ∈ m.functions.toList, c.name = f.name → c = f)
    (hNoTrap : ∀ nm ∈ ResidentFallback.helperNames.toList,
      ∀ c ∈ m.functions.toList, c.name ≠ nm)
    (noImp : m.imports = #[])
    (absent : ResidentPanicReport.appendBoundsName ∉ (m.functions.map (·.name)).toList)
    (hNoSilent : ∀ c ∈ (ResidentPanicReport.installBounds floorReportDescriptor m).functions.toList,
      ∀ r ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList,
        c.name = r.name → c ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList)
    (hAlloc : ∃ frontPos, frontPos < m.globals.size ∧
      m.globals[frontPos]? = some rprHeapStartGlobal ∧
      m.functions.find? (·.name == ResidentAllocator.allocateName) =
        some (ResidentAllocator.allocateFunction (m.cacheGlobalKinds.size + frontPos)) ∧
      (∀ f, m.functions.find? (·.name == ResidentAllocator.frontierName) = some f →
        f = ResidentAllocator.frontierFunction (m.cacheGlobalKinds.size + frontPos)) ∧
      (∀ f, m.functions.find? (·.name == ResidentAllocator.setFrontierName) = some f →
        f = ResidentAllocator.setFrontierFunction (m.cacheGlobalKinds.size + frontPos)) ∧
      ((∀ f, m.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
          f = ResidentAllocator.rewindFunction (m.cacheGlobalKinds.size + frontPos)) ∨
        (∃ floorPos, floorPos < m.globals.size ∧ floorPos ≠ frontPos ∧
          m.globals[floorPos]? = some rprHeapStartGlobal ∧
          (∀ f, m.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
            f = ResidentAllocator.cacheAwareRewindFunction
              (m.cacheGlobalKinds.size + frontPos) (m.cacheGlobalKinds.size + floorPos))))) :
    ∃ final, ResidentPanicReport.reserveRange floorReportDescriptor
      (ResidentPanicReport.installBounds floorReportDescriptor m) = .ok final := by
  let n := ResidentPanicReport.installBounds floorReportDescriptor m
  obtain ⟨val, cache⟩ := install_ok m hVal noImp hNoRt hMem absent
  obtain ⟨extra, hx, he⟩ := functions floorReportDescriptor m
  change n = _ at he
  have report : ∀ f ∈ #[ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor].toList,
      ∀ c ∈ n.functions.toList, c.name = f.name → c = f := by
    intro f hf c hc eq
    rw [he, Array.toList_append, Array.toList_map] at hc
    rcases List.mem_append.mp hc with hm | hm
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      rw [(replace_spec g).1] at eq
      rw [hReportFns f hf g hg eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      have no : f.name ∉ ((ResidentArray.boundsFunctions none).map (·.name)).toList := by
        rcases hf with rfl | rfl | rfl <;> decide +kernel
      exact ((replace_spec f).2.2.resolve_right (fun hs =>
        no (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨f, hs.1, rfl⟩))).1
    · rcases hx with rfl | rfl
      · cases hm
      · simp only [List.mem_singleton] at hm
        subst c
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact absurd eq (by decide +kernel)
        · rfl
        · exact absurd eq (by decide +kernel)
  have noTrap : ∀ nm ∈ ResidentFallback.helperNames.toList,
      ∀ c ∈ n.functions.toList, c.name ≠ nm := by
    intro nm hn c hc eq
    rw [he, Array.toList_append, Array.toList_map] at hc
    rcases List.mem_append.mp hc with hm | hm
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      rw [(replace_spec g).1] at eq; exact hNoTrap nm hn g hg eq
    · rcases hx with rfl | rfl
      · cases hm
      · simp only [List.mem_singleton] at hm
        subst c
        have no : writer.name ∉ ResidentFallback.helperNames.toList := by decide +kernel
        exact no (eq ▸ hn)
  have rt : n.runtimeOperations = #[] := by rw [he]; exact hNoRt
  have mem : n.memory = some ResidentRuntime.residentMemory := by rw [he]; exact hMem
  have ds : n.dataSegments = #[] := by rw [he]; exact hData
  have reset : ResidentPanicReport.resetName ∈ n.exports.toList := by rw [he]; exact hResetExp
  obtain ⟨final, ok, _⟩ := reserveRange_ok_of_general_linked floorReportDescriptor n val
    rt mem ds hFinish reset report noTrap hNoSilent (by
      have gl : n.globals = m.globals := by rw [he]
      rw [gl]
      unfold n
      rw [cache, allocator_lookup m ResidentAllocator.allocateName (by decide +kernel),
        allocator_lookup m ResidentAllocator.frontierName (by decide +kernel),
        allocator_lookup m ResidentAllocator.setFrontierName (by decide +kernel),
        allocator_lookup m ResidentAllocator.rewindName (by decide +kernel)]
      exact hAlloc)
  exact ⟨final, ok⟩

end ArrayCoverage.Bounds

private theorem reserveRange_of_pruned_ext
    (suite : ExtFamilySuite)
    (routed m5 pruned : Fir.Wasm.Module) (extDecls : Array Name)
    (kept : Std.HashSet Name) (newMap : Std.HashMap Name Nat)
    (frontPos : Nat) (floorPos? : Option Nat)
    (hPrVal : validateModule pruned = .ok ())
    (hPrImp : pruned.imports = #[])
    (hPrNoRt : pruned.runtimeOperations = #[])
    (hPrMem : pruned.memory = some ResidentRuntime.residentMemory)
    (hPrDS : pruned.dataSegments = #[])
    (hResetExp : ResidentPanicReport.resetName ∈ pruned.exports.toList)
    (hPrFnNd : (pruned.functions.map (·.name)).toList.Nodup)
    (hM5FnNd : (m5.functions.map (·.name)).toList.Nodup)
    (hPrCKEq : pruned.cacheGlobalKinds.size = 2 * (m5.initializers.filter kept.contains).size)
    (hPrFnsSz : pruned.functions.size = (m5.functions.filter (fun f => kept.contains f.name)).size)
    (hPrFnsAt : ∀ i (h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size) (h2 : i < pruned.functions.size),
      pruned.functions[i].name = (m5.functions.filter (fun f => kept.contains f.name))[i].name ∧
      pruned.functions[i].params = (m5.functions.filter (fun f => kept.contains f.name))[i].params ∧
      pruned.functions[i].results = (m5.functions.filter (fun f => kept.contains f.name))[i].results ∧
      pruned.functions[i].locals = (m5.functions.filter (fun f => kept.contains f.name))[i].locals ∧
      (m5.functions.filter (fun f => kept.contains f.name))[i].body.mapM
        (remapInstruction m5.initializers newMap m5.cacheGlobalCount
          (2 * (m5.initializers.filter kept.contains).size)) = .ok pruned.functions[i].body)
    (hM5FnOrigin : ∀ fn ∈ m5.functions.toList,
      (∃ (i : Nat) (h1 : i < routed.functions.size), fn.name = routed.functions[i].name ∧
        ((∀ x ∈ routed.functions[i].body, NoRuntimeOpInstr x) →
          (∀ c ∈ functionCalls routed.functions[i] [], c ∉ extDecls.toList) →
          (TailCall.rewriteFunction routed.functions[i]).1 = routed.functions[i] →
          routed.functions[i].name ≠ ResidentAllocator.rewindName →
          fn = routed.functions[i])) ∨
      1 ≤ coreFamilyOfName fn.name ∨ suite.reserved fn.name = true ∨ fn.name = TagCoverage.name)
    (hRepFns : ∀ f ∈ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toList,
      ∀ c ∈ routed.functions.toList, c.name = f.name → c = f)
    (hNoFallback : ∀ fn ∈ routed.functions.toList, fn.name ∉ ResidentFallback.helperNames.toList)
    (hNoWriter : ∀ fn ∈ routed.functions.toList, fn.name ≠ ResidentPanicReport.appendBoundsName)
    (hNoSilent : ∀ c ∈ (ResidentPanicReport.installBounds floorReportDescriptor pruned).functions.toList,
      ∀ r ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList,
        c.name = r.name → c ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList)
    (hFrontLt : frontPos < pruned.globals.size)
    (hFrontGlob : pruned.globals[frontPos]? = some rprHeapStartGlobal)
    (hAllocKept : ResidentAllocator.allocateName ∈ kept)
    (hAlloc5 : ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList)
    (hFront5 : ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList)
    (hSetFront5 : ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList)
    (hRew5 : ExtRewindInM5 m5 pruned frontPos floorPos?) :
    ∃ final : Fir.Wasm.Module,
      ResidentPanicReport.reserveRange floorReportDescriptor
        (ResidentPanicReport.installBounds floorReportDescriptor pruned) = .ok final := by
  have hPrFnMem : ∀ fn ∈ pruned.functions.toList,
      ∃ orig ∈ (m5.functions.filter (fun f => kept.contains f.name)).toList,
        fn.name = orig.name ∧
        orig.body.mapM (remapInstruction m5.initializers newMap m5.cacheGlobalCount
          (2 * (m5.initializers.filter kept.contains).size)) = .ok fn.body ∧
        fn.params = orig.params ∧ fn.results = orig.results ∧ fn.locals = orig.locals := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size := hPrFnsSz ▸ hi
    have hAt := hPrFnsAt i h1 hi
    exact ⟨(m5.functions.filter (fun f => kept.contains f.name))[i],
      Array.getElem_mem_toList h1, hAt.1, hAt.2.2.2.2, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1⟩
  have hFindAlloc := (ext_remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
    (ResidentAllocator.allocateFunction 0) (ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos))
    (ResidentAllocator.allocateFunction (pruned.cacheGlobalKinds.size + frontPos))
    (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
    hAlloc5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).2 hAllocKept
  have hFindFront := (ext_remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
    (ResidentAllocator.frontierFunction 0) (ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos))
    (ResidentAllocator.frontierFunction (pruned.cacheGlobalKinds.size + frontPos))
    (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
    hFront5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).1
  have hFindSetFront := (ext_remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
    (ResidentAllocator.setFrontierFunction 0) (ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos))
    (ResidentAllocator.setFrontierFunction (pruned.cacheGlobalKinds.size + frontPos))
    (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
    hSetFront5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).1
  have hRewindSpec :
      (∀ f, pruned.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
          f = ResidentAllocator.rewindFunction (pruned.cacheGlobalKinds.size + frontPos)) ∨
        (∃ floorPos, floorPos < pruned.globals.size ∧ floorPos ≠ frontPos ∧
          pruned.globals[floorPos]? = some rprHeapStartGlobal ∧
          (∀ f, pruned.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
            f = ResidentAllocator.cacheAwareRewindFunction
              (pruned.cacheGlobalKinds.size + frontPos) (pruned.cacheGlobalKinds.size + floorPos))) := by
    cases floorPos? with
    | none =>
        left
        exact (ext_remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
          (ResidentAllocator.rewindFunction 0) (ResidentAllocator.rewindFunction (m5.cacheGlobalCount + frontPos))
          (ResidentAllocator.rewindFunction (pruned.cacheGlobalKinds.size + frontPos))
          (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
          hRew5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).1
    | some floorPos =>
        right; obtain ⟨hFlLt, hFlNe, hFlGlob, hCARew5⟩ := hRew5
        exact ⟨floorPos, hFlLt, hFlNe, hFlGlob,
          (ext_remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
            (ResidentAllocator.cacheAwareRewindFunction 0 1)
            (ResidentAllocator.cacheAwareRewindFunction (m5.cacheGlobalCount + frontPos) (m5.cacheGlobalCount + floorPos))
            (ResidentAllocator.cacheAwareRewindFunction (pruned.cacheGlobalKinds.size + frontPos) (pruned.cacheGlobalKinds.size + floorPos))
            (fun k => if k == 0 then m5.cacheGlobalCount + frontPos else m5.cacheGlobalCount + floorPos)
            (fun k => if k == 0 then pruned.cacheGlobalKinds.size + frontPos else pruned.cacheGlobalKinds.size + floorPos)
            hCARew5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun k => by split <;> exact ⟨Nat.le_add_right _ _, by omega⟩)).1⟩
  have hRepFacts := ext_panicReport_floor_facts
  have hSpec := coreFamilyOfName_zero_specials
  exact ArrayCoverage.Bounds.reserve_installed pruned
    hPrVal hPrNoRt hPrMem hPrDS hRepFacts.1 hResetExp
    (fun f hf c hc hCNm => by
      obtain ⟨orig, hOrigF, hONm, hRemap, hOP, hOR, hOL⟩ := hPrFnMem c hc
      rw [Array.toList_filter, List.mem_filter] at hOrigF
      have hFZ : coreFamilyOfName f.name = 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact hSpec.2.1
        · exact hSpec.2.2.1
        · exact hSpec.2.2.2.1
      have hFNotSuite : suite.reserved f.name = false := by
        cases hB : suite.reserved f.name with
        | false => rfl
        | true =>
            have hD := suite.reservedDisjoint hB
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl | rfl
            · exact absurd rfl hD.2.2.2.2.1
            · exact absurd rfl hD.2.2.2.2.2.1
            · exact absurd rfl hD.2.2.2.2.2.2.1
      rcases hM5FnOrigin orig hOrigF.1 with ⟨i, hi, hINm, hIEq⟩ | hPos | hSH | hTag
      · have hRAt := hRepFns f hf routed.functions[i] (Array.getElem_mem_toList hi) (by rw [← hINm, ← hONm, hCNm])
        have hFNR : ∀ x ∈ f.body, NoRuntimeOpInstr x := fun x hx => noRuntimeOp_of_bool x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact List.all_eq_true.mp hRepFacts.2.1 x hx
          · exact List.all_eq_true.mp hRepFacts.2.2.1 x hx
          · exact List.all_eq_true.mp hRepFacts.2.2.2.1 x hx)
        have hFNoCalls : ∀ cl ∈ functionCalls f [], cl ∉ extDecls.toList := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · rw [hRepFacts.2.2.2.2.2.2.2.2.2.1]; intro _ h; cases h
          · rw [hRepFacts.2.2.2.2.2.2.2.2.2.2.1]; intro _ h; cases h
          · rw [hRepFacts.2.2.2.2.2.2.2.2.2.2.2]; intro _ h; cases h
        have hFTC : (TailCall.rewriteFunction f).1 = f := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact (panicReport_tailCall_eq_self floorReportDescriptor).1
          · exact hRepFacts.2.2.2.2.1
          · exact (panicReport_tailCall_eq_self floorReportDescriptor).2
        have hFNeRew : f.name ≠ ResidentAllocator.rewindName := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact hRepFacts.2.2.2.2.2.2.1
          · exact hRepFacts.2.2.2.2.2.2.2.1
          · exact hRepFacts.2.2.2.2.2.2.2.2.1
        have hOrigEqF : orig = f := (hIEq (hRAt ▸ hFNR) (hRAt ▸ hFNoCalls) (hRAt ▸ hFTC) (hRAt ▸ hFNeRew)).trans hRAt
        have hFNoG : f.body.all noGlobalAccessBool = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact panicReport_noGlobalAccess.1
          · exact hRepFacts.2.2.2.2.2.1
          · exact panicReport_noGlobalAccess.2
        rw [hOrigEqF] at hRemap hOP hOR hOL
        have hBEq : f.body = c.body := ext_body_eq_of_remap_noGlobal hRemap hFNoG
        cases c; cases f; dsimp only at hCNm hOP hOR hOL hBEq
        congr 1; exact hBEq.symm
      · rw [← hONm, hCNm, hFZ] at hPos; omega
      · rw [← hONm, hCNm, hFNotSuite] at hSH; cases hSH
      · rw [← hONm, hCNm] at hTag
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;> exact absurd hTag (by decide +kernel))
    (fun nm hNm c hc hCNm => by
      obtain ⟨orig, hOrigF, hONm, _⟩ := hPrFnMem c hc
      rw [Array.toList_filter, List.mem_filter] at hOrigF
      have hNmZ : coreFamilyOfName nm = 0 := beq_iff_eq.mp (List.all_eq_true.mp hSpec.2.2.2.2.1 nm hNm)
      rcases hM5FnOrigin orig hOrigF.1 with ⟨i, hi, hINm, _⟩ | hPos | hSH | hTag
      · exact hNoFallback routed.functions[i] (Array.getElem_mem_toList hi) (by rw [← hINm, ← hONm, hCNm]; exact hNm)
      · rw [← hONm, hCNm, hNmZ] at hPos; omega
      · exact (suite.reservedDisjoint (by rw [← hONm, hCNm] at hSH; exact hSH)).2.2.2.1 hNm
      · rw [← hONm, hCNm] at hTag
        rw [hTag, fallback_helperNames_eq] at hNm
        exact absurd hNm (by decide +kernel))
    hPrImp
    (by
      intro h
      rw [Array.toList_map] at h
      obtain ⟨c, hc, hCNm⟩ := List.mem_map.mp h
      obtain ⟨orig, hOrigF, hONm, _⟩ := hPrFnMem c hc
      rw [Array.toList_filter, List.mem_filter] at hOrigF
      have eq := hONm.symm.trans hCNm
      rcases hM5FnOrigin orig hOrigF.1 with ⟨i, hi, hINm, _⟩ | hPos | hSH | hTag
      · exact hNoWriter _ (Array.getElem_mem_toList hi) (hINm.symm.trans eq)
      · rw [eq, hSpec.2.2.1] at hPos; omega
      · exact (suite.reservedDisjoint hSH).2.2.2.2.2.1 eq
      · rw [hTag] at eq
        exact absurd eq (by decide +kernel))
    hNoSilent
    ⟨frontPos, hFrontLt, hFrontGlob, hFindAlloc, hFindFront, hFindSetFront, hRewindSpec⟩

private def declCallsStruct : Instruction → List Name → List Name
  | .call (.declaration name), acc => name :: acc
  | .block _ body, acc | .loop _ body, acc => declCallsStructList body acc
  | .ifElse t e, acc => declCallsStructList e (declCallsStructList t acc)
  | _, acc => acc
where
  declCallsStructList : List Instruction → List Name → List Name
    | [], acc => acc
    | i :: rest, acc => declCallsStructList rest (declCallsStruct i acc)

private theorem declCallsStructList_eq_foldl : ∀ (xs : List Instruction) (acc : List Name),
    declCallsStruct.declCallsStructList xs acc = xs.foldl instructionCalls acc := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro acc; cases xs with
      | nil => rfl
      | cons hd tl =>
          simp only [declCallsStruct.declCallsStructList, List.foldl_cons]
          rw [ih (sizeOf tl) (by simp +arith) tl rfl]
          congr 1
          cases hd with
          | call t => cases t <;> simp [declCallsStruct, instructionCalls]
          | block _ b | loop _ b =>
              simp only [declCallsStruct, instructionCalls]
              exact ih (sizeOf b) (by simp +arith) b rfl acc
          | ifElse t e =>
              simp only [declCallsStruct, instructionCalls]
              rw [ih (sizeOf t) (by simp +arith) t rfl acc, ih (sizeOf e) (by simp +arith) e rfl]
          | _ => simp [declCallsStruct, instructionCalls]

private theorem ext_allocator_body_facts (idx fIdx : Nat) :
    (functionCalls (ResidentAllocator.allocateFunction idx) []).all (· == ResidentAllocator.oomTrapName) = true ∧
    functionCalls (ResidentAllocator.frontierFunction idx) [] = [] ∧
    functionCalls (ResidentAllocator.setFrontierFunction idx) [] = [] ∧
    functionCalls (ResidentAllocator.rewindFunction idx) [] = [] ∧
    functionCalls (ResidentAllocator.cacheAwareRewindFunction idx fIdx) [] = [] ∧
    (∀ x ∈ (ResidentAllocator.allocateFunction idx).body, NoRuntimeOpInstr x) ∧
    (∀ x ∈ (ResidentAllocator.frontierFunction idx).body, NoRuntimeOpInstr x) ∧
    (∀ x ∈ (ResidentAllocator.setFrontierFunction idx).body, NoRuntimeOpInstr x) ∧
    (∀ x ∈ (ResidentAllocator.rewindFunction idx).body, NoRuntimeOpInstr x) ∧
    (∀ x ∈ (ResidentAllocator.cacheAwareRewindFunction idx fIdx).body, NoRuntimeOpInstr x) ∧
    coreFamilyOfName ResidentAllocator.oomTrapName = 4 ∧
    (some ResidentRuntime.residentMemory != some ResidentRuntime.residentMemory) = false := by
  have hNAlloc : normRemapInstrs id (ResidentAllocator.allocateFunction idx).body =
      normRemapInstrs (fun _ => idx) (ResidentAllocator.allocateFunction 0).body := rfl
  have hNFront : normRemapInstrs id (ResidentAllocator.frontierFunction idx).body =
      normRemapInstrs (fun _ => idx) (ResidentAllocator.frontierFunction 0).body := rfl
  have hNSetF : normRemapInstrs id (ResidentAllocator.setFrontierFunction idx).body =
      normRemapInstrs (fun _ => idx) (ResidentAllocator.setFrontierFunction 0).body := rfl
  have hNRew : normRemapInstrs id (ResidentAllocator.rewindFunction idx).body =
      normRemapInstrs (fun _ => idx) (ResidentAllocator.rewindFunction 0).body := rfl
  have hNCARew : normRemapInstrs id (ResidentAllocator.cacheAwareRewindFunction idx fIdx).body =
      normRemapInstrs (fun k => if k == 0 then idx else fIdx) (ResidentAllocator.cacheAwareRewindFunction 0 1).body := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide⟩
  · unfold functionCalls; rw [functionCalls_of_normRemap_eq _ _ _ hNAlloc [], ← declCallsStructList_eq_foldl]; decide +kernel
  · unfold functionCalls; rw [functionCalls_of_normRemap_eq _ _ _ hNFront [], ← declCallsStructList_eq_foldl]; decide +kernel
  · unfold functionCalls; rw [functionCalls_of_normRemap_eq _ _ _ hNSetF [], ← declCallsStructList_eq_foldl]; decide +kernel
  · unfold functionCalls; rw [functionCalls_of_normRemap_eq _ _ _ hNRew [], ← declCallsStructList_eq_foldl]; decide +kernel
  · unfold functionCalls; rw [functionCalls_of_normRemap_eq _ _ _ hNCARew [], ← declCallsStructList_eq_foldl]; decide +kernel
  · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp
      (noRuntimeOp_of_normRemap_eq (fun _ => idx) _ _ hNAlloc (by decide +kernel)) x hx)
  · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp
      (noRuntimeOp_of_normRemap_eq (fun _ => idx) _ _ hNFront (by decide +kernel)) x hx)
  · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp
      (noRuntimeOp_of_normRemap_eq (fun _ => idx) _ _ hNSetF (by decide +kernel)) x hx)
  · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp
      (noRuntimeOp_of_normRemap_eq (fun _ => idx) _ _ hNRew (by decide +kernel)) x hx)
  · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp
      (noRuntimeOp_of_normRemap_eq (fun k => if k == 0 then idx else fIdx) _ _ hNCARew (by decide +kernel)) x hx)

open ArrayCoverage

private theorem laterTemp_prefixed (v : FVarId) (hv : v ∈ Plan1Witness.laterTemps.toList) :
    v.name.toString.startsWith "_fir_" = true ∨ v.name.toString.startsWith "inline" = true := by
  rw [Plan1Witness.laterTemps, Array.toList_map, Array.toList_flatMap, Array.toList_flatMap] at hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hl
  obtain ⟨st, _, hs⟩ := List.mem_flatMap.mp hr
  have all : ∀ s, s ∈ lcAllResidentSteps := by intro s; cases s <;> decide +kernel
  exact lcCallSiteLocalsPrefixed st (all st) r (Array.mem_toList_iff.mp hs) l (Array.mem_toList_iff.mp h)

private theorem ext_closedReportPolicy_availableCallSiteRewrites
    (prep routed : Fir.Wasm.Module) (entries : Array Name)
    (hRtTagSame : routed.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag) :
    rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps routed =
      (if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[]) ++
        registry (declsOf routed) := by
  let midSteps : Array ResidentLinker.Step :=
    #[ResidentLinker.Step.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
      .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters, .cacheSets, .scalarBoxesAvailable]
  let restSteps : Array ResidentLinker.Step :=
    (if prep.runtimeOperations.contains .isShared then (#[ResidentLinker.Step.isShared] : Array ResidentLinker.Step) else #[]) ++
    midSteps ++ ResidentLinker.closedApplicationFamilySteps
  have hAvailCommonEq : ResidentLinker.availableCommonSteps prep =
      (if prep.runtimeOperations.contains .getTag then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++
      (if prep.runtimeOperations.contains .isShared then (#[ResidentLinker.Step.isShared] : Array ResidentLinker.Step) else #[]) ++
      midSteps := by
    unfold ResidentLinker.availableCommonSteps ResidentLinker.commonSteps
    dsimp only [midSteps]
    generalize prep.runtimeOperations.contains .getTag = b1
    generalize prep.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> rfl
  have hStepsEq : (closedReportPolicy prep entries).steps =
      (if prep.runtimeOperations.contains .getTag then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++
      restSteps := by
    change ResidentLinker.availableCommonSteps prep ++ ResidentLinker.closedApplicationFamilySteps = _
    rw [hAvailCommonEq]; simp only [restSteps, Array.append_assoc]
  have rest : restSteps.flatMap rlCallSiteRewritesForStep =
      plan2Batch.flatMap rlCallSiteRewritesForStep := by
    let pre : List ResidentLinker.Step := [.getObjTagNatAvailable, .readProjections,
      .allocator, .closureProjections, .closureMatches, .constructors, .immediateNaturals,
      .partialApplications, .setters, .increments, .releases, .tagSetters, .cacheSets]
    have eq : restSteps.toList = (if prep.runtimeOperations.contains .isShared then
        [.isShared] else []) ++ pre ++ (plan2Batch.toList ++ [.directSelfTailCallsAvailable]) := by
      unfold restSteps
      rw [Array.toList_append, Array.toList_append]
      split <;> rfl
    have none : pre.flatMap (fun x => (rlCallSiteRewritesForStep x).toList) = [] := rfl
    apply Array.ext'
    rw [Array.toList_flatMap, Array.toList_flatMap, eq, List.flatMap_append, List.flatMap_append, none,
      List.flatMap_append]
    have last : [ResidentLinker.Step.directSelfTailCallsAvailable].flatMap
        (fun x => (rlCallSiteRewritesForStep x).toList) = [] := rfl
    rw [last, List.append_nil, List.append_nil]
    split <;> rfl
  rw [hStepsEq, ← plan_registry routed, ← hRtTagSame]
  let first : Array ResidentLinker.Step :=
    if routed.runtimeOperations.contains .getTag then #[.getTag] else #[]
  change ((first ++ restSteps).flatMap rlCallSiteRewritesForStep).filter (selectedBy routed) =
    _ ++ (plan2Batch.flatMap rlCallSiteRewritesForStep).filter (selectedBy routed)
  have firstEq : (first.flatMap rlCallSiteRewritesForStep).filter (selectedBy routed) =
      (if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[]) := by
    unfold first
    split
    · rename_i h
      change #[rrGetTagCallSiteRewrite].filter (selectedBy routed) = #[rrGetTagCallSiteRewrite]
      have a : selectedBy routed rrGetTagCallSiteRewrite = true := h
      simp [a]
    · rfl
  rw [← firstEq, ← rest]
  apply Array.ext'
  simp only [Array.toList_filter, Array.toList_flatMap, Array.toList_append, List.flatMap_append,
    List.filter_append]

/-- Assemble the link using the actual refined function array, including
the case where an object result is made more precise. -/
private theorem linkModule_of_refined
    (policy : ResidentLinker.Policy) (inst original routed mT m5 pruned : Fir.Wasm.Module)
    (pubExports : Array Name)
    (hPolVal : rlValidatePolicy policy = .ok ())
    (hValInst : validateModule inst = .ok ())
    (hPolPub : policy.publicExports = some pubExports)
    (hPolValEach : policy.validateEachStep = false)
    (hRouteOk : CachedExport.route inst pubExports = .ok original)
    (hValCS : ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites policy.steps original) original = .ok ())
    (hRefEq : NumericRefinement.applyToModule (rlAvailableCallSiteRewrites policy.steps original)
      original = routed)
    (hHasRel : policy.steps.contains .releases = true)
    (hSTCOk : rlSourceTailCalls policy.steps (ResidentRelease.specializeCheckedDecrements routed) = .ok mT)
    (hMTVal : validateModule mT = .ok ())
    (hApplyPlannedOk : rlApplyStepsPlanned mT.functions.size policy.steps.toList #[] mT = .ok m5)
    (hPruneOk : ResidentDeadCode.pruneToExports m5 pubExports false = .ok pruned)
    (hCheckPost : rlCheckPostconditions policy pruned = .ok ()) :
    ResidentLinker.linkModule policy inst = .ok pruned := by
  unfold ResidentLinker.linkModule
  simp only [hPolVal, hValInst, hPolPub, Bind.bind, Except.bind, pure, Except.pure]
  rw [hRouteOk]; simp only [Except.mapError]
  rw [hValCS]; dsimp only
  unfold NumericRefinement.applyToModule at hRefEq
  rw [hRefEq]
  simp only [hHasRel, ↓reduceIte]
  rw [hSTCOk]; dsimp only
  rw [hMTVal]; simp only [hPolValEach, Bool.false_eq_true, ↓reduceIte]
  rw [hApplyPlannedOk]; dsimp only
  unfold rlTransform
  dsimp only
  rw [hPruneOk]; simp only [Except.mapError]
  rw [hCheckPost]

private theorem linkModule_refusal
    (policy : ResidentLinker.Policy) (inst original routed mT : Fir.Wasm.Module)
    (pubExports : Array Name)
    (hPolVal : rlValidatePolicy policy = .ok ())
    (hValInst : validateModule inst = .ok ())
    (hPolPub : policy.publicExports = some pubExports)
    (hPolValEach : policy.validateEachStep = false)
    (hRouteOk : CachedExport.route inst pubExports = .ok original)
    (hValCS : ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites policy.steps original) original = .ok ())
    (hRefEq : NumericRefinement.applyToModule (rlAvailableCallSiteRewrites policy.steps original)
      original = routed)
    (hHasRel : policy.steps.contains .releases = true)
    (hSTCOk : rlSourceTailCalls policy.steps (ResidentRelease.specializeCheckedDecrements routed) = .ok mT)
    (hMTVal : validateModule mT = .ok ())
    {k n} (early : k ≠ Concrete.TargetSizeLimit.binaryBytes)
    (bad : rlApplyStepsPlanned mT.functions.size policy.steps.toList #[] mT =
      .error (.tooLarge k n early)) :
    ResidentLinker.linkModule policy inst = .error (.tooLarge k n early) := by
  unfold ResidentLinker.linkModule
  simp only [hPolVal, hValInst, hPolPub, Bind.bind, Except.bind, pure, Except.pure]
  rw [hRouteOk]; simp only [Except.mapError]
  rw [hValCS]; dsimp only
  unfold NumericRefinement.applyToModule at hRefEq
  rw [hRefEq]
  simp only [hHasRel, ↓reduceIte]
  rw [hSTCOk]; dsimp only
  rw [hMTVal]; simp only [hPolValEach, Bool.false_eq_true, ↓reduceIte]
  rw [bad]

/-- Either static bounds suffice or every genuine oversize failure of
the actual linker has been excluded. -/
def RoutedChecks (prep inst routed : Fir.Wasm.Module) (entries : Array Name) : Prop :=
  CoreLinkableModule routed ∨ ∃ p, FirstFailure.Surface routed ∧ FirstFailure.Sources p routed ∧
    ∀ k n (early : k ≠ Concrete.TargetSizeLimit.binaryBytes),
      ResidentLinker.linkModule (closedReportPolicy prep entries) inst = .error (.tooLarge k n early) →
      Exceeds p k n → False

set_option maxHeartbeats 1800000 in
/-- Complete end-to-end `ResidentLinker.linkModule` + `ResidentPanicReport.reserveRange` coverage
for any validated `prep` / `installed` / `routed` pipeline carrying suite-owned external imports! -/
theorem linkModule_and_finalize_ok_of_ext_suite
    (suite : ExtFamilySuite)
    (prep inst original : Fir.Wasm.Module) (entries : Array Name)
    (hEntriesNd : entries.toList.Nodup)
    (hValInst : validateModule inst = .ok ())
    (hRouteOk : CachedExport.route inst ((entries.map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName) = .ok original)
    (hValR : validateModule original = .ok ())
    (hCacheR : CacheGlobalsBacked original)
    (hMemR : original.memory = some ResidentRuntime.residentMemory)
    (hDataR : original.dataSegments = #[])
    (hExtModNameR : ∀ imp ∈ (original.imports.filter (·.operation?.isNone)).toList, imp.moduleName ≠ "fir")
    (hExtOwnedR : ∀ imp ∈ (original.imports.filter (·.operation?.isNone)).toList, ∀ d, imp.declaration? = some d →
      suite.BeforePlan d imp.signature)
    (hRtTagSame : original.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag)
    (hRtSharedSame : original.runtimeOperations.contains .isShared = prep.runtimeOperations.contains .isShared)
    (hCoreR : RoutedChecks prep inst original entries)
    (hInitsInFnsR : ∀ init ∈ original.initializers.toList, init ∈ (original.functions.map (·.name)).toList)
    (hSrcZeroR : ∀ fn ∈ original.functions.toList, coreFamilyOfName fn.name = 0)
    (hNoProbeR : ∀ fn ∈ original.functions.toList, fn.name ≠ rlRewriteProbeName)
    (hNoSuiteHelpR : ∀ fn ∈ original.functions.toList, suite.reserved fn.name = false)
    (hNoSuiteHelpExpR : ∀ e ∈ original.exports.toList, suite.reserved e = false)
    (hNoFallbackR : ∀ fn ∈ original.functions.toList, fn.name ∉ ResidentFallback.helperNames.toList)
    (hNoWriter : ∀ fn ∈ original.functions.toList, fn.name ≠ ResidentPanicReport.appendBoundsName)
    (hNoBoundsR : ∀ fn ∈ original.functions.toList,
      (∀ b ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, fn.name ≠ b.name))
    (hRepFnsR : ∀ f ∈ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toList,
      ∀ c ∈ original.functions.toList, c.name = f.name → c = f)
    (hExpNoMemR : original.exports.any (·.toString == "memory") = false)
    (hEntriesInExpR : ∀ e ∈ entries.toList, binaryName e ∈ original.exports.toList)
    (hResetInExpR : ResidentPanicReport.resetName ∈ original.exports.toList)
    (hNoGTLocR : ∀ fn ∈ original.functions.toList,
      ((fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
        fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
       (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
        fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false)))
    (hLaterR : ∀ fn ∈ original.functions.toList, Plan1Witness.Fresh fn)
    (hGuardedR : ∀ fn ∈ original.functions.toList, NumericRefinement.Guarded fn.body) :
    ∃ pruned final : Fir.Wasm.Module,
      ResidentLinker.linkModule (closedReportPolicy prep entries) inst = .ok pruned ∧
      ResidentPanicReport.reserveRange floorReportDescriptor
        (ResidentPanicReport.installBounds floorReportDescriptor pruned) = .ok final := by
  let pubExports := (entries.map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  -- 1. Validate policy & call-site rewrites on `original`
  have hPubNd : pubExports.toList.Nodup := closedReportPolicy_pubExports_nodup entries hEntriesNd
  have hPolVal : rlValidatePolicy (closedReportPolicy prep entries) = .ok () :=
    validatePolicy_closedApplicationAvailable_ok prep hEntriesNd
  have owned : ∀ i ∈ original.imports.toList, ∀ n, i.declaration? = some n →
      suite.BeforePlan n i.signature := by
    intro imp himp d hD
    apply hExtOwnedR imp _ d hD
    rw [Array.toList_filter, List.mem_filter]
    refine ⟨himp, ?_⟩
    cases hK : imp.key with
    | runtime _ => simp [Import.declaration?, hK] at hD
    | external _ => simp [Import.operation?, hK]
  have hAvailCS : rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps original =
      (if original.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[]) ++
        registry (declsOf original) :=
    ext_closedReportPolicy_availableCallSiteRewrites prep original entries hRtTagSame
  have availableSub : (rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps original).toList.Sublist
      (rrGetTagCallSiteRewrite :: SiteTable.all.toList) := by
    rw [hAvailCS, Array.toList_append, registry, Array.toList_filter]
    split
    · exact List.Sublist.cons_cons _ List.filter_sublist
    · exact List.Sublist.cons _ List.filter_sublist
  have getTagSig : original.runtimeOperations.contains .getTag = true →
      original.callSignature? rrGetTagCallSiteRewrite.target = some rrGetTagCallSiteRewrite.signature := by
    change _ → original.callSignature? (.runtime .getTag) = some _
    intro hGT
    obtain ⟨hImpEqR, _⟩ := imports_and_validExtImps_of_validate original hValR hExtModNameR
    have hIn : RuntimeOp.getTag ∈ original.runtimeOperations.toList :=
      Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hGT)
    obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hIn
    have hMemImp : runtimeImport k .getTag ∈ original.imports.toList := by
      rw [hImpEqR, Array.toList_append, List.mem_append]
      refine Or.inl ?_
      rw [← hAt]; exact Array.mem_toList_iff.mpr (Array.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩)
    unfold Module.callSignature?; dsimp only
    have hAny : (original.imports.any fun x => x.key == ImportKey.runtime .getTag) = true := by
      obtain ⟨j, hj, hAtJ⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMemImp)
      exact Array.any_eq_true.mpr ⟨j, hj, by rw [hAtJ]; rfl⟩
    simp [hAny]; rfl
  have hValCS : ResidentCallSite.validateRewrites
      (rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps original) original = .ok () := by
    apply SiteTable.validate original _ availableSub
    intro r hr
    rw [hAvailCS, Array.toList_append, List.mem_append] at hr
    rcases hr with h | h
    · split at h
      · rename_i on
        change r ∈ [rrGetTagCallSiteRewrite] at h
        rw [List.mem_singleton.mp h]; exact getTagSig on
      · cases h
    exact (registry_sig_before_plan suite original owned r h).1
  let sites := rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps original
  obtain ⟨routed, hRefEq⟩ : ∃ routed, NumericRefinement.applyToModule sites original = routed :=
    ⟨_, rfl⟩
  let extImps := TagCoverage.remaining (routed.imports.filter (·.operation?.isNone))
  let extDecls := extImps.filterMap (·.declaration?)
  have origin : ∀ f ∈ routed.functions.toList, ∃ g ∈ original.functions.toList,
      NumericRefinement.Change g f := by
    intro f hf
    rw [← hRefEq, NumericRefinement.applyToModule, Array.toList_map] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact ⟨g, hg, NumericRefinement.change sites g⟩
  have preserve {P : Name → Prop} (prev : ∀ g ∈ original.functions.toList, P g.name) :
      ∀ f ∈ routed.functions.toList, P f.name := by
    intro f hf
    obtain ⟨g, hg, e⟩ := origin f hf
    rw [e.name]; exact prev _ hg
  have hValR : validateModule routed = .ok () := by
    rw [← hRefEq]
    exact NumericRefinement.module_valid sites original hValR (fun f hf => .inr (.inl (hGuardedR f hf)))
  have hCacheR : CacheGlobalsBacked routed := by
    rw [← hRefEq]; exact NumericRefinement.backed sites original hCacheR
  have hMemR : routed.memory = some ResidentRuntime.residentMemory := by
    rw [← hRefEq]; exact hMemR
  have hDataR : routed.dataSegments = #[] := by
    rw [← hRefEq]; exact hDataR
  have hExtModNameR : ∀ imp ∈ (routed.imports.filter (·.operation?.isNone)).toList, imp.moduleName ≠ "fir" := by
    rw [← hRefEq]; exact hExtModNameR
  have hExtOwnedR : ∀ imp ∈ (routed.imports.filter (·.operation?.isNone)).toList, ∀ d, imp.declaration? = some d →
      suite.BeforePlan d imp.signature := by
    rw [← hRefEq]; exact hExtOwnedR
  have hRtTagSame : routed.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag := by
    rw [← hRefEq]; exact hRtTagSame
  have hRtSharedSame : routed.runtimeOperations.contains .isShared = prep.runtimeOperations.contains .isShared := by
    rw [← hRefEq]; exact hRtSharedSame
  have hCoreR : RoutedChecks prep inst routed entries := by
    rw [← hRefEq]
    rcases hCoreR with core | ⟨p,ops,src,no⟩
    · exact .inl core
    · exact .inr ⟨p,ops,⟨src.ops,src.dispatch,src.descriptors,src.captures⟩,no⟩
  have hNoSuiteHelpExpR : ∀ e ∈ routed.exports.toList, suite.reserved e = false := by
    rw [← hRefEq]; exact hNoSuiteHelpExpR
  have hExpNoMemR : routed.exports.any (·.toString == "memory") = false := by
    rw [← hRefEq]; exact hExpNoMemR
  have hEntriesInExpR : ∀ e ∈ entries.toList, binaryName e ∈ routed.exports.toList := by
    rw [← hRefEq]; exact hEntriesInExpR
  have hResetInExpR : ResidentPanicReport.resetName ∈ routed.exports.toList := by
    rw [← hRefEq]; exact hResetInExpR
  have hInitsInFnsR : ∀ init ∈ routed.initializers.toList, init ∈ (routed.functions.map (·.name)).toList := by
    rw [← hRefEq, NumericRefinement.names]; exact hInitsInFnsR
  have hSrcZeroR := preserve (P := fun n => coreFamilyOfName n = 0) hSrcZeroR
  have hNoProbeR := preserve (P := fun n => n ≠ rlRewriteProbeName) hNoProbeR
  have hNoSuiteHelpR := preserve (P := fun n => suite.reserved n = false) hNoSuiteHelpR
  have hNoFallbackR := preserve (P := fun n => n ∉ ResidentFallback.helperNames.toList) hNoFallbackR
  have hNoWriter := preserve (P := fun n => n ≠ ResidentPanicReport.appendBoundsName) hNoWriter
  have hNoBoundsR := preserve (P := fun n => ∀ b ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, n ≠ b.name) hNoBoundsR
  have hRepFnsR : ∀ f ∈ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toList,
      ∀ c ∈ routed.functions.toList, c.name = f.name → c = f := by
    intro f hf c hc eq
    obtain ⟨g, hg, e⟩ := origin c hc
    have same := hRepFnsR f hf g hg (e.name.symm.trans eq)
    subst g
    apply e.fixed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl
  have hNoGTLocR : ∀ fn ∈ routed.functions.toList,
      ((fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
        fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
       (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
        fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false)) := by
    intro f hf
    obtain ⟨g, hg, e⟩ := origin f hf
    rw [e.params, e.same_names, e.same_names]
    exact hNoGTLocR g hg
  have hLaterR : ∀ f ∈ routed.functions.toList, Plan1Witness.Fresh f := by
    intro f hf v hv
    obtain ⟨g, hg, e⟩ := origin f hf
    rw [e.params, e.same_names]
    exact hLaterR g hg v hv
  have hGuardedR : ∀ f ∈ routed.functions.toList, NumericRefinement.Guarded f.body := by
    intro f hf
    obtain ⟨g, hg, e⟩ := origin f hf
    rw [e.body]
    exact hGuardedR g hg
  -- 2. `specializeCheckedDecrements` & `sourceTailCalls`
  obtain ⟨mS, hMSDef⟩ : ∃ mS, mS = ResidentRelease.specializeCheckedDecrements routed := ⟨_, rfl⟩
  have hMSAll := hMSDef ▸ specializeCheckedDecrements_ok_of_validated_with_ext routed hValR hCacheR hExtModNameR
  have hMSVal : validateModule mS = .ok () := hMSAll.1
  have hMSFns : mS.functions = routed.functions := hMSAll.2.2.1
  have hMSMem : mS.memory = routed.memory := by rw [hMSDef]; rfl
  have hMSDS : mS.dataSegments = routed.dataSegments := by rw [hMSDef]; rfl
  have hMSIn : mS.initializers = routed.initializers := by rw [hMSDef]; rfl
  have hMSCD : mS.closureDispatch = routed.closureDispatch := by rw [hMSDef]; rfl
  have hMSCDe : mS.closureDescriptors = routed.closureDescriptors := by rw [hMSDef]; rfl
  have hMSExp : mS.exports = routed.exports := by rw [hMSDef]; rfl
  have hMSImp : mS.imports.filter (·.operation?.isNone) = routed.imports.filter (·.operation?.isNone) := hMSAll.2.2.2.1
  have hMSRtSub : ∀ op, (op ∈ mS.runtimeOperations.toList → op ∈ routed.runtimeOperations.toList) ∧
      ((∀ n k, op ≠ .cacheSet n k) →
        (op ∈ mS.runtimeOperations.toList ↔ op ∈ routed.runtimeOperations.toList)) := hMSAll.2.2.2.2
  obtain ⟨mT, hMTDef⟩ : ∃ mT, mT = { mS with functions := mS.functions.map fun f => (TailCall.rewriteFunction f).1 } := ⟨_, rfl⟩
  have hSTCOk' : rlSourceTailCalls (closedReportPolicy prep entries).steps mS = .ok mT := by
    rw [hMTDef]; exact sourceTailCalls_closedApplicationAvailable_ok prep mS entries
  have hMTVal : validateModule mT = .ok () := by
    obtain ⟨r, _, hElimF, hValR'⟩ := TailCall.eliminateDirectSelfCalls_total mS hMSVal
    have hEqR : r.module = mT := by
      unfold TailCall.eliminateDirectSelfCalls at hElimF
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, TailCall.rewriteFold] at hElimF
      rw [← hElimF, hMTDef]
    rw [← hEqR]; exact hValR'
  have hMTMem : mT.memory = routed.memory := by rw [hMTDef]; exact hMSMem
  have hMTDS : mT.dataSegments = routed.dataSegments := by rw [hMTDef]; exact hMSDS
  have hMTIn : mT.initializers = routed.initializers := by rw [hMTDef]; exact hMSIn
  have hMTCD : mT.closureDispatch = routed.closureDispatch := by rw [hMTDef]; exact hMSCD
  have hMTCDe : mT.closureDescriptors = routed.closureDescriptors := by rw [hMTDef]; exact hMSCDe
  have hMTExp : mT.exports = routed.exports := by rw [hMTDef]; exact hMSExp
  have hMTImp : mT.imports.filter (·.operation?.isNone) = routed.imports.filter (·.operation?.isNone) := by rw [hMTDef]; exact hMSImp
  have hMTFnsDef : mT.functions = routed.functions.map fun f => (TailCall.rewriteFunction f).1 := by
    rw [hMTDef, hMSFns]
  have hMTCache : CacheGlobalsBacked mT := by
    have hCacheBridge : ∀ fnName calls xs,
        CacheGlobalIndicesBackedInInstrs routed fnName calls xs →
        CacheGlobalIndicesBackedInInstrs mT fnName calls xs := by
      intro fnName calls xs
      induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; cases xs with
          | nil => intro _; simp [CacheGlobalIndicesBackedInInstrs]
          | cons hd tl =>
              intro hAll
              unfold CacheGlobalIndicesBackedInInstrs at hAll ⊢
              refine ⟨?_, ih (sizeOf tl) (by simp +arith) tl rfl hAll.2⟩
              cases hd with
              | globalGet _ _ | globalSet _ _ => simpa [Module.cacheGlobalCount, hMTIn] using hAll.1
              | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hAll.1
              | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hAll.1.1, ih (sizeOf e) (by simp +arith) e rfl hAll.1.2⟩
              | _ => trivial
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hfn
    have h1 : i < routed.functions.size := by rw [hMTFnsDef, Array.size_map] at hi; exact hi
    have hAt : mT.functions[i] = (TailCall.rewriteFunction routed.functions[i]).1 := by
      simp only [hMTFnsDef, Array.getElem_map]
    rw [hAt]
    exact hCacheBridge _ _ _ (tailCall_rewriteFunction_preserves_cacheGlobalBacked routed routed.functions[i]
      (hCacheR routed.functions[i] (Array.getElem_mem h1)))
  have hMTSz : mT.functions.size = routed.functions.size := by rw [hMTFnsDef, Array.size_map]
  have hMTAt : ∀ i (h1 : i < routed.functions.size) (h2 : i < mT.functions.size),
      mT.functions[i].name = routed.functions[i].name ∧
      mT.functions[i].params = routed.functions[i].params ∧
      mT.functions[i].results = routed.functions[i].results ∧
      mT.functions[i].locals = routed.functions[i].locals := by
    intro i h1 h2
    have hAt : mT.functions[i] = (TailCall.rewriteFunction routed.functions[i]).1 := by
      simp only [hMTFnsDef, Array.getElem_map]
    rw [hAt]; exact Coverage.tailCall_rewrite_preserves_shape routed.functions[i]
  have hMTRtIff : ∀ op, (∀ n k, op ≠ .cacheSet n k) →
      (op ∈ mT.runtimeOperations.toList ↔ op ∈ routed.runtimeOperations.toList) := by
    intro op hNe; rw [hMTDef]; exact (hMSRtSub op).2 hNe
  have hTagMT : mT.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag := by
    rw [← hRtTagSame]; apply Bool.eq_iff_iff.mpr
    simp only [Array.contains_iff_mem, ← Array.mem_toList_iff, hMTRtIff .getTag (by intro _ _ h; cases h)]
  have hShMT : mT.runtimeOperations.contains .isShared = prep.runtimeOperations.contains .isShared := by
    rw [← hRtSharedSame]; apply Bool.eq_iff_iff.mpr
    simp only [Array.contains_iff_mem, ← Array.mem_toList_iff, hMTRtIff .isShared (by intro _ _ h; cases h)]
  have hCoreMT : CoreLinkableModule mT ∨
      ∃ p, FirstFailure.Surface mT ∧ FirstFailure.Sources p mT ∧
        ∀ k n (early : k ≠ Concrete.TargetSizeLimit.binaryBytes),
          rlApplyStepsPlanned mT.functions.size (closedReportPolicy prep entries).steps.toList #[] mT =
            .error (.tooLarge k n early) → Exceeds p k n → False := by
    have fromR : ∀ op ∈ mT.runtimeOperations, op ∈ routed.runtimeOperations :=
      fun op h => Array.mem_toList_iff.mp ((hMSRtSub op).1 (by rw [hMTDef] at h; exact Array.mem_toList_iff.mpr h))
    rcases hCoreR with core | ⟨p,ops,src,no⟩
    · exact .inl ⟨fun op h => core.1 op (fromR op h), hMTCD.symm ▸ core.2.1,
        hMTCDe.symm ▸ core.2.2.1, hMTCDe.symm ▸ core.2.2.2⟩
    refine .inr ⟨p,fun op h => ops op (fromR op h),⟨fun op h => src.ops op (fromR op h),
      by rw [hMTCD]; exact src.dispatch, by rw [hMTCDe]; exact src.descriptors,
      by rw [hMTCDe]; exact src.captures⟩,?_⟩
    intro k n early bad
    exact no k n early (linkModule_refusal (closedReportPolicy prep entries) inst original routed mT pubExports
      hPolVal hValInst rfl rfl hRouteOk hValCS hRefEq (closedReportPolicy_hasReleases prep entries)
      (hMSDef ▸ hSTCOk') hMTVal early bad)
  have eligible : Eligible mT := by
    rcases hCoreMT with core | ⟨_,ops,_⟩
    · exact core.eligible
    · exact fun op h => (ops op h).1
  have checks : ProviderChecks mT := by
    rcases hCoreMT with core | ⟨p,_,src,no⟩
    · exact .inl core
    refine .inr ⟨p,src,?_⟩
    intro k n fail exc
    have early : k ≠ .binaryBytes := by rintro rfl; exact exc.2
    refine no k n early ?_ exc
    have bad := (probeFailure (early := early)).mpr fail
    unfold Plan1Witness.firstBatch at bad
    rw [applyStepsPlanned_closedApp_split mT.functions.size prep mT entries, ← hTagMT, ← hShMT, bad]
    rfl
  have initsT : ∀ init ∈ mT.initializers.toList, init ∈ (mT.functions.map (·.name)).toList := by
    intro init hInit
    have hInR := hInitsInFnsR init (hMTIn ▸ hInit)
    rw [Array.toList_map] at hInR
    obtain ⟨fn, hFn, rfl⟩ := List.mem_map.mp hInR
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hFn)
    have hIT : i < mT.functions.size := hMTSz.symm ▸ hi
    rw [Array.toList_map]
    exact List.mem_map.mpr ⟨mT.functions[i], Array.getElem_mem_toList hIT,
      ((hMTAt i hi hIT).1.trans (congrArg Function.name hAt))⟩
  have freshT : ∀ f ∈ mT.functions.toList, Plan1Witness.Fresh f := by
    intro f hf v hv
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have hAt := hMTAt i (hMTSz ▸ hi) hi
    rw [hAt.2.1, hAt.2.2.2]
    exact hLaterR routed.functions[i] (Array.getElem_mem_toList (hMTSz ▸ hi)) v hv
  -- Plan 1 installs the tag helper if it is imported.
  obtain ⟨bounds,m2,hPlan1Ok,hNeeded,hM2Val,hM2Cache,hM2Mem,hM2Imps,hExtValid,hM2In,hM2CD,hM2CDe,hM2DS,
      hM2Sz,hM2Pref,hM2NewFam,hM2ExpSub,hM2AllocExp,hM2FamFns,hM2FamExps,hM2RtSpec,hM2RtNd,
      frontPos,hFrontLt2,hFrontGlob2,hAllocIn2,hOnceIn2,hDecIn2⟩ :=
    TagCoverage.plan mT hMTVal hMTCache (hMTImp ▸ hExtModNameR)
      (fun imp himp d hD => (hExtOwnedR imp (hMTImp ▸ himp) d hD).admissible (hMTMem.trans hMemR))
      (fun fn hfn => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
        rw [(hMTAt i (hMTSz ▸ hi) hi).1]; exact hSrcZeroR routed.functions[i] (Array.getElem_mem_toList (hMTSz ▸ hi)))
      (fun fn hfn => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
        rw [(hMTAt i (hMTSz ▸ hi) hi).1]; exact hNoProbeR routed.functions[i] (Array.getElem_mem_toList (hMTSz ▸ hi)))
      (hMTExp ▸ hExpNoMemR) (Or.inr (hMTMem.trans hMemR))
      (fun fn hfn => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
        have hAt := hMTAt i (hMTSz ▸ hi) hi
        rw [hAt.2.1, hAt.2.2.2]; exact hNoGTLocR routed.functions[i] (Array.getElem_mem_toList (hMTSz ▸ hi)))
      eligible checks
  -- Only imports for the second batch should still be present.
  have remaining : ∀ i ∈ extImps.toList, ∀ d, i.declaration? = some d → suite.Routed d i.signature := by
    intro i hi d decl
    obtain ⟨mem,ne⟩ := TagCoverage.remaining_iff.mp hi
    exact (hExtOwnedR i mem d decl).routed (fun eq => ne (decl.trans (congrArg some eq)))
  have remEq : TagCoverage.remaining (Provider.externals mT) = extImps :=
    congrArg TagCoverage.remaining hMTImp
  rw [remEq] at hM2Imps hExtValid hNeeded
  obtain ⟨m3, floorPos?, hCacheOk, hM3Val, hM3Cache, hM3Mem, hM3Imps, hM3In, hM3CD, hM3CDe, hM3DS,
      hM3Sz, hM3Pref, hM3NewFam, hM3ExpSub, hM3FamFns, hM3FamExps, hM3RtSpec, hM3RtNd,
      hFrontLt3, hFrontGlob3, hFrontFn3, hSetFrontFn3, hAllocFn3, hRecFn3, hOomFn3, hOnceFn3, hDecIn3, hRew3⟩ :=
    TagCoverage.cache m2 frontPos extImps hExtValid (fun i hi d he => (remaining i hi d he).safe)
      hM2Imps hM2Val hM2Cache hM2Mem hM2FamFns hM2FamExps
      (by rw [hM2CDe]; exact bounds.1)
      (by rw [hM2CDe]; exact bounds.2)
      hFrontLt2 hFrontGlob2 hAllocIn2 hOnceIn2 hDecIn2
  -- 5. Plan 2 (`plan2Batch`) via `plan2_ok_of_ext_suite`!
  have hM3NoProbe : ∀ fn ∈ m3.functions.toList, fn.name ≠ rlRewriteProbeName := by
    intro fn hfn; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    by_cases hI2 : i < m2.functions.size
    · rw [(hM3Pref i hI2 hi).1]
      by_cases hIT : i < mT.functions.size
      · rw [(hM2Pref i hIT hI2).1, (hMTAt i (hMTSz ▸ hIT) hIT).1]
        exact hNoProbeR routed.functions[i] (Array.getElem_mem_toList (hMTSz ▸ hIT))
      · rcases hM2NewFam i (Nat.le_of_not_lt hIT) hI2 with hPos | tag
        · intro hEq; rw [hEq, coreFamilyOfName_zero_specials.1] at hPos; omega
        · rw [tag]; exact TagCoverage.safe
    · have hPos := hM3NewFam i (Nat.le_of_not_lt hI2) hi
      intro hEq; rw [hEq, coreFamilyOfName_zero_specials.1] at hPos; omega
  have hM3NoSuiteHelp : ∀ fn ∈ m3.functions.toList, suite.reserved fn.name = false := by
    intro fn hfn; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    cases hB : suite.reserved m3.functions[i].name with
    | false => rfl
    | true =>
        exfalso; have hZ := (suite.reservedDisjoint hB).1
        by_cases hI2 : i < m2.functions.size
        · rw [(hM3Pref i hI2 hi).1] at hB hZ
          by_cases hIT : i < mT.functions.size
          · rw [(hM2Pref i hIT hI2).1, (hMTAt i (hMTSz ▸ hIT) hIT).1] at hB
            rw [hNoSuiteHelpR routed.functions[i] (Array.getElem_mem_toList (hMTSz ▸ hIT))] at hB; cases hB
          · rcases hM2NewFam i (Nat.le_of_not_lt hIT) hI2 with hPos | tag
            · omega
            · rw [tag,suite.tag_free] at hB; cases hB
        · have hPos := hM3NewFam i (Nat.le_of_not_lt hI2) hi; omega
  have hM3NoSuiteHelpExp : ∀ e ∈ m3.exports.toList, suite.reserved e = false := by
    intro e he
    cases hB : suite.reserved e with
    | false => rfl
    | true =>
        exfalso; have hD := suite.reservedDisjoint hB
        have hInFns := ((moduleShapeFacts_iff m3).mp (ecValidateModuleParts hM3Val).1).exportsInFns e he
        rw [Array.toList_map] at hInFns; obtain ⟨fn, hFn, rfl⟩ := List.mem_map.mp hInFns
        rw [hM3NoSuiteHelp fn hFn] at hB; cases hB
  have hM3InitsInFns : ∀ init ∈ m3.initializers.toList, init ∈ (m3.functions.map (·.name)).toList := by
    intro init hInit
    rw [hM3In, hM2In, hMTIn] at hInit
    have hInR := hInitsInFnsR init hInit
    rw [Array.toList_map] at hInR; obtain ⟨fn, hFn, rfl⟩ := List.mem_map.mp hInR
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hFn)
    have hIT : i < mT.functions.size := hMTSz.symm ▸ hi
    have hI2 : i < m2.functions.size := Nat.lt_of_lt_of_le hIT hM2Sz
    have hI3 : i < m3.functions.size := Nat.lt_of_lt_of_le hI2 hM3Sz
    rw [Array.toList_map]; refine List.mem_map.mpr ⟨m3.functions[i], Array.getElem_mem_toList hI3, ?_⟩
    rw [(hM3Pref i hI2 hI3).1, (hM2Pref i hIT hI2).1, (hMTAt i hi hIT).1, hAt]
  have guardedT : ∀ f ∈ mT.functions.toList, NumericRefinement.Guarded f.body := by
    intro f hf
    rw [hMTFnsDef, Array.toList_map] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact NumericRefinement.guarded_tail g (hGuardedR g hg)
  have needed3 := Plan1Witness.cache_fresh _ _ _ (hNeeded initsT freshT guardedT) (by
    intro d hd
    rw [Array.toList_filterMap] at hd
    obtain ⟨imp, himp, he⟩ := List.mem_filterMap.mp hd
    exact (remaining imp himp d he).safe.1) hCacheOk
  have prepared3 : ∀ fn ∈ m3.functions.toList, ∀ r ∈ (registry (declsOf m3)).toList,
      fn.body.any (rcsInstructionCalls r.target) = true → Plan1Witness.Prepared fn := by
    intro fn hf r hr used
    obtain ⟨d, hd, ht⟩ := active_target _ r hr
    rw [ht] at used
    rw [declsOf, hM3Imps, Array.toList_filterMap, Array.toList_append, List.filterMap_append,
      ← Array.toList_filterMap, runtimeImports_filterMap_decl, List.toList_toArray, List.nil_append,
      ← Array.toList_filterMap] at hd
    exact needed3 fn hf d hd used
  have ready3 : ∀ fn ∈ m3.functions.toList, NumericRefinement.Ready (registry (declsOf m3)) fn := by
    intro fn hf
    by_cases h : NumericRefinement.Safe fn
    · exact .inr h
    refine .inl (.inr ?_)
    intro r hr _
    cases use : fn.body.any (rcsInstructionCalls r.target) with
    | false => rfl
    | true => exact False.elim (h (prepared3 fn hf r (Array.mem_toList_iff.mpr hr) use).2)
  have fresh3 : ∀ fn ∈ m3.functions.toList, ∀ r ∈ (registry (declsOf m3)).toList,
      fn.body.any (rcsInstructionCalls r.target) = true → ∀ l ∈ r.locals.toList,
        fn.params.any (·.1 == l.1) = false ∧ fn.locals.any (·.1 == l.1) = false := by
    intro fn hf r hr used l hl
    obtain ⟨st, hs, hst⟩ := site_step hr
    exact (prepared3 fn hf r hr used).1 l.1 (Plan1Witness.laterTemp st hs r hst l hl)
  obtain ⟨m4, hPlan2Ok, hM4Val, hM4Cache, hM4Mem, hM4Imp, hM4Rt, hM4G, hM4In, hM4CD, hM4CDe, hM4DS,
      hM4Sz, hM4Pref, hM4NewFam, hM4ExpSub, hM4FamFns⟩ :=
    plan2_ok_of_ext_suite suite m3 extImps hM3Val hM3Cache hM3Mem hM3Imps
      hExtValid remaining ready3 fresh3 hM3RtNd hM3FamFns hM3NoProbe
      hM3NoSuiteHelp hM3FamExps hM3NoSuiteHelpExp
      (fun op hop => by
        have hSp := hM3RtSpec op hop; have hSp2 := hM2RtSpec op hSp.1
        refine FirstFailure.classify ?_ hSp2.2 hSp.2
        rcases hCoreMT with core | ⟨p,ops,src,no⟩
        · exact .inl (core.1 op (Array.mem_toList_iff.mp hSp2.1))
        refine .inr ⟨ops op (Array.mem_toList_iff.mp hSp2.1),p,?_,?_⟩
        · intro v kind mem
          have h := (hM3RtSpec _ (Array.mem_toList_iff.mpr mem)).1
          exact src.ops _ (Array.mem_toList_iff.mp (hM2RtSpec _ h).1)
        intro k n fail exc
        have early : k ≠ .binaryBytes := by rintro rfl; exact exc.2
        refine no k n early ?_ exc
        have bad := (probeFailure (early := early)).mpr fail
        rw [applyStepsPlanned_closedApp_split mT.functions.size prep mT entries, ← hTagMT, ← hShMT]
        simp only [hPlan1Ok, Bind.bind, Except.bind, pure, Except.pure]
        have hCS : rlApplyStep false .cacheSets m2 = .ok m3 := by
          unfold rlApplyStep rlTransform; dsimp only; rw [hCacheOk]; rfl
        rw [hCS]; dsimp only; rw [bad])
      ⟨ResidentAllocator.frontierFunction _, hFrontFn3, rfl, rfl⟩
      ⟨ResidentAllocator.setFrontierFunction _, hSetFrontFn3, rfl, rfl⟩
      ⟨ResidentAllocator.allocateFunction _, hAllocFn3, rfl, rfl⟩
      ⟨ResidentAllocator.recycleFunction _, hRecFn3, rfl, rfl⟩
      ⟨ResidentAllocator.oomTrapFunction _, hOomFn3, rfl, rfl⟩
      ⟨rrcIncOnceFn, hOnceFn3, rfl, rfl⟩
      hDecIn3 hM3InitsInFns
  -- 6. Helper tail calls (`Batch2.helperTailCalls_ok_of_post_plan2`)!
  obtain ⟨m5, hM5Def⟩ : ∃ m5, m5 = rlHelperTailCalls mT.functions.size m4 := ⟨_, rfl⟩
  obtain ⟨hM5Val, hM5Cache, hM5Mem, hM5Imp, hM5Rt, hM5Exp, hM5G, hM5In, hM5CD, hM5CDe, hM5DS,
      hM5Sz, hM5At, hM5FamFns⟩ :=
    hM5Def ▸ helperTailCalls_ok_of_post_plan2 m4 mT.functions.size hM4Val hM4Cache hM4Mem hM4Imp hM4Rt hM4FamFns
  -- 7. `applyStepsPlanned` splits cleanly into Plan 1 + `.cacheSets` + Plan 2 + `helperTailCalls`
  have hApplyPlannedOk : rlApplyStepsPlanned mT.functions.size (closedReportPolicy prep entries).steps.toList #[] mT = .ok m5 := by
    rw [applyStepsPlanned_closedApp_split mT.functions.size prep mT entries]
    rw [← hTagMT, ← hShMT]
    simp only [hPlan1Ok, Bind.bind, Except.bind, pure, Except.pure]
    have hCS : rlApplyStep false .cacheSets m2 = .ok m3 := by
      unfold rlApplyStep rlTransform; dsimp only; rw [hCacheOk]; rfl
    rw [hCS]; dsimp only; rw [hPlan2Ok]; dsimp only; rw [hM5Def]
  -- 8. Dead-code pruning (`Validation.pruneToExports_ok_of_validated_closed`)!
  have hPubInM5 : ∀ e ∈ pubExports.toList, e ∈ m5.exports.toList := by
    intro e he; rw [hM5Exp]
    apply hM4ExpSub; apply hM3ExpSub
    simp only [pubExports, Array.toList_push, Array.toList_append, List.mem_append, List.mem_singleton] at he
    rcases he with (hEnt | hAlloc) | rfl
    · rw [Array.toList_map] at hEnt; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hEnt
      exact hM2ExpSub _ (hMTExp.symm ▸ hEntriesInExpR x hx)
    · exact hM2AllocExp e hAlloc
    · exact hM2ExpSub _ (hMTExp.symm ▸ hResetInExpR)
  obtain ⟨pruned, kept, hPruneOk, hPrVal, hPrImp, hPrRt, hPrExp, hPrGlobs, hPrMem, hPrDS,
      _, _, hPrInits, hPrFnsSz, hPrFnsAt, hPrKeptSub, _⟩ :=
    pruneToExports_ok_of_validated_closed m5 pubExports hM5Val hM5Imp hM5Cache hPubNd hPubInM5
  -- 9. Check postconditions & assemble `ResidentLinker.linkModule`!
  have hCheckPost : rlCheckPostconditions (closedReportPolicy prep entries) pruned = .ok () := by
    unfold rlCheckPostconditions
    have hMemNe := (ext_allocator_body_facts 0 0).2.2.2.2.2.2.2.2.2.2.2
    rw [hPrVal, hPrMem, hM5Mem, hPrImp, hPrRt, hPrExp]
    simp only [closedReportPolicy, ResidentLinker.closedApplicationAvailablePolicy,
      hMemNe, Array.isEmpty_empty, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Option.map_some, beq_self_eq_true, pubExports, pure, Except.pure]
  have hLinkModOk : ResidentLinker.linkModule (closedReportPolicy prep entries) inst = .ok pruned :=
    linkModule_of_refined (closedReportPolicy prep entries) inst original routed mT m5 pruned pubExports
      hPolVal hValInst rfl rfl hRouteOk hValCS hRefEq (closedReportPolicy_hasReleases prep entries)
      (hMSDef ▸ hSTCOk') hMTVal hApplyPlannedOk (hPruneOk false) hCheckPost
  -- 10. Install the reporting bounds helpers before reserving the report range.
  have hM5FnOrigin : ∀ fn ∈ m5.functions.toList,
      (∃ (i : Nat) (h1 : i < routed.functions.size), fn.name = routed.functions[i].name ∧
        ((∀ x ∈ routed.functions[i].body, NoRuntimeOpInstr x) →
          (∀ c ∈ functionCalls routed.functions[i] [], c ∉ extDecls.toList) →
          (TailCall.rewriteFunction routed.functions[i]).1 = routed.functions[i] →
          routed.functions[i].name ≠ ResidentAllocator.rewindName →
          fn = routed.functions[i])) ∨
      1 ≤ coreFamilyOfName fn.name ∨ suite.reserved fn.name = true ∨ fn.name = TagCoverage.name := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have hI4 : i < m4.functions.size := hM5Sz ▸ hi
    have hAt5 := hM5At i hI4 hi
    by_cases hI3 : i < m3.functions.size
    · have hAt4 := hM4Pref i hI3 hI4
      by_cases hI2 : i < m2.functions.size
      · have hAt3 := hM3Pref i hI2 hI3
        by_cases hIT : i < mT.functions.size
        · have hAt2 := hM2Pref i hIT hI2
          have hIR : i < routed.functions.size := hMTSz ▸ hIT
          have hAtT := hMTAt i hIR hIT
          left; refine ⟨i, hIR, by rw [hAt5.1, hAt4.1, hAt3.1, hAt2.1, hAtT.1], fun hNR hNoExt hTC hNeRew => ?_⟩
          have hEqT : mT.functions[i] = routed.functions[i] := by
            simp only [hMTFnsDef, Array.getElem_map, hTC]
          have hEq2 : m2.functions[i] = routed.functions[i] := (hAt2.2.2 (hEqT ▸ hNR)).trans hEqT
          have hEq3 : m3.functions[i] = routed.functions[i] := (hAt3.2.2 (hEq2 ▸ hNeRew) (hEq2 ▸ hNR)).trans hEq2
          have hEq4 : m4.functions[i] = routed.functions[i] := (hAt4.2.2 (hEq3 ▸ hNR) (by rw [hEq3]; exact hNoExt)).trans hEq3
          exact (hAt5.2.2.2.1 hIT).trans hEq4
        · right; rw [hAt5.1, hAt4.1, hAt3.1]
          exact (hM2NewFam i (Nat.le_of_not_lt hIT) hI2).imp_right Or.inr
      · right; left; rw [hAt5.1, hAt4.1]; exact hM3NewFam i (Nat.le_of_not_lt hI2) hI3
    · right; rw [hAt5.1]; exact (hM4NewFam i (Nat.le_of_not_lt hI3) hI4).imp_right (fun h => Or.inl h.1)
  have origin : ∀ f ∈ m4.functions.toList, BoundsOrigin f := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    by_cases h3 : i < m3.functions.size
    · have h43 := (hM4Pref i h3 hi).1
      by_cases h2 : i < m2.functions.size
      · have h32 := (hM3Pref i h2 h3).1
        by_cases ht : i < mT.functions.size
        · have hr : i < routed.functions.size := hMTSz ▸ ht
          intro b hb he
          rw [h43, h32, (hM2Pref i ht h2).1, (hMTAt i hr ht).1] at he
          exact absurd he (hNoBoundsR _ (Array.getElem_mem_toList hr) b hb)
        · rcases hM2NewFam i (Nat.le_of_not_lt ht) h2 with core | tag
          · apply boundsOrigin_of_core; rw [h43, h32]; exact core
          · intro b hb he
            rw [h43,h32,tag] at he
            have off : ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all
                fun x => x.name != TagCoverage.name) = true := by decide +kernel
            exact False.elim ((bne_iff_ne.mp (List.all_eq_true.mp off b hb)) he.symm)
      · apply boundsOrigin_of_core; rw [h43]
        exact hM3NewFam i (Nat.le_of_not_lt h2) h3
    · rcases hM4NewFam i (Nat.le_of_not_lt h3) hi with pos | both
      · exact boundsOrigin_of_core _ pos
      · exact both.2
  obtain ⟨same, prune, hNoSilent⟩ := Bounds.no_silent_after_pruning floorReportDescriptor
    m4 mT.functions.size pubExports hM4Val hM4Cache hM4Mem hM4Imp hM4Rt hM4FamFns origin
    hPubNd (fun e he => hM5Exp ▸ hPubInM5 e he)
  have heq : same = pruned := by
    have eq := hPruneOk false
    rw [hM5Def, prune] at eq
    exact Except.ok.inj eq
  subst same
  have hAllocLift : ∀ (f : Function), f ∈ m3.functions.toList →
      (∀ x ∈ f.body, NoRuntimeOpInstr x) → (∀ c ∈ functionCalls f [], c ∉ extDecls.toList) →
      (TailCall.rewriteFunction f).1 = f → f ∈ m5.functions.toList := by
    intro f hf hNR hNoExt hTC
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have hI4 : i < m4.functions.size := Nat.lt_of_lt_of_le hi hM4Sz
    have hI5 : i < m5.functions.size := hM5Sz.symm ▸ hI4
    have h4Eq : m4.functions[i] = f := ((hM4Pref i hi hI4).2.2 (hAt ▸ hNR) (by rw [hAt]; exact hNoExt)).trans hAt
    have h5Eq : m5.functions[i] = f := ((hM5At i hI4 hI5).2.2.2.2 (h4Eq ▸ hTC)).trans h4Eq
    rw [← h5Eq]; exact Array.getElem_mem_toList hI5
  have hCK35 : m3.cacheGlobalKinds.size = m5.cacheGlobalCount := by
    rw [Module.cacheGlobalKinds_size_of_validateModule hM3Val]
    simp only [Module.cacheGlobalCount, hM5In, hM4In]
  have hAllocNoExt : ∀ (f : Function), functionCalls f [] = [] → ∀ c ∈ functionCalls f [], c ∉ extDecls.toList := by
    intro f hEmpty c hc; rw [hEmpty] at hc; cases hc
  have hOomNotExt : ResidentAllocator.oomTrapName ∉ extDecls.toList := by
    intro hIn; rw [Array.toList_filterMap] at hIn
    obtain ⟨imp, himp, hD⟩ := List.mem_filterMap.mp hIn
    have hZ := (remaining imp himp _ hD).safe.1
    have h4 := (ext_allocator_body_facts 0 0).2.2.2.2.2.2.2.2.2.2.1
    omega
  have hAF := ext_allocator_body_facts (m5.cacheGlobalCount + frontPos) 0
  have hAlloc5 : ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList :=
    hAllocLift _ (hCK35 ▸ hAllocFn3) hAF.2.2.2.2.2.1
      (fun c hc => by have hEq := beq_iff_eq.mp (List.all_eq_true.mp hAF.1 c hc); subst hEq; exact hOomNotExt)
      (allocator_tailCall_eq_self _ 0).2.2.1
  have hFront5 : ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList :=
    hAllocLift _ (hCK35 ▸ hFrontFn3) hAF.2.2.2.2.2.2.1
      (hAllocNoExt _ hAF.2.1) (allocator_tailCall_eq_self _ 0).1
  have hSetFront5 : ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList :=
    hAllocLift _ (hCK35 ▸ hSetFrontFn3) hAF.2.2.2.2.2.2.2.1
      (hAllocNoExt _ hAF.2.2.1) (allocator_tailCall_eq_self _ 0).2.1
  have hRew5 : ExtRewindInM5 m5 pruned frontPos floorPos? := by
    cases floorPos? with
    | none =>
        exact hAllocLift _ (hCK35 ▸ hRew3) hAF.2.2.2.2.2.2.2.2.1
          (hAllocNoExt _ hAF.2.2.2.1) (allocator_tailCall_eq_self _ 0).2.2.2.2.2.1
    | some floorPos =>
        obtain ⟨hFlLt3, hFlNe, hFlGlob3, hCARew3⟩ := hRew3
        have hAF2 := ext_allocator_body_facts (m5.cacheGlobalCount + frontPos) (m5.cacheGlobalCount + floorPos)
        exact ⟨by rw [hPrGlobs, hM5G, hM4G]; exact hFlLt3, hFlNe, by rw [hPrGlobs, hM5G, hM4G]; exact hFlGlob3,
          hAllocLift _ (hCK35 ▸ hCARew3) hAF2.2.2.2.2.2.2.2.2.2.1
            (hAllocNoExt _ hAF2.2.2.2.2.1) (allocator_tailCall_eq_self _ _).2.2.2.2.2.2⟩
  have hPrFnNd := firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff pruned).mp (ecValidateModuleParts hPrVal).1).fnNamesNodup
  have hM5FnNd := firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff m5).mp (ecValidateModuleParts hM5Val).1).fnNamesNodup
  have hPrCKEq : pruned.cacheGlobalKinds.size = 2 * (m5.initializers.filter kept.contains).size := by
    rw [Module.cacheGlobalKinds_size_of_validateModule hPrVal]; simp only [Module.cacheGlobalCount, hPrInits]
  have hAllocKept : ResidentAllocator.allocateName ∈ kept :=
    hPrKeptSub _ (by simp [pubExports, ResidentLinker.allocatorExports])
  have hResetInPr : ResidentPanicReport.resetName ∈ pruned.exports.toList := by
    rw [hPrExp]; simp [pubExports]
  obtain ⟨final, hResOk⟩ := reserveRange_of_pruned_ext suite routed m5 pruned extDecls kept _ frontPos floorPos?
    hPrVal hPrImp hPrRt (hPrMem.trans hM5Mem) (hPrDS.trans (hM5DS.trans (hM4DS.trans (hM3DS.trans (hM2DS.trans (hMTDS.trans hDataR))))))
    hResetInPr hPrFnNd hM5FnNd hPrCKEq hPrFnsSz hPrFnsAt hM5FnOrigin hRepFnsR hNoFallbackR hNoWriter hNoSilent
    (by rw [hPrGlobs, hM5G, hM4G]; exact hFrontLt3) (by rw [hPrGlobs, hM5G, hM4G]; exact hFrontGlob3)
    hAllocKept hAlloc5 hFront5 hSetFront5 hRew5
  exact ⟨pruned, final, hLinkModOk, hResOk⟩

set_option maxHeartbeats 1200000 in
/-- Linking succeeds when no checked prefix of the resident plan can
produce a source-justified size refusal. Static bounds also suffice. -/
theorem link_ok_of_providers_checked
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.planned d.name ∨ d.name = TagCoverage.name ∨ d.name = `panicCore)
    (hCore : (∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) ∨
      (∀ k n, Fir.Compiler.BinaryHonesty.LinkRefusal m.program entries k n →
        Exceeds m.program k n → False)) :
    ∃ raw lowered linked report,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare lowered) (entries.map binaryName))
        (BinaryNames.prepare lowered) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.runtimeOperations.isEmpty = true ∧
      linked.imports.all (·.operation?.isNone) = true ∧
      linked.imports = #[] ∧
      (∀ e ∈ entries, binaryName e ∈ linked.exports) := by
  have hNames := Coverage.accepted_program_names_unique hAcc
  obtain ⟨raw, lowered, hLow, hValRaw, hTail, hValLow⟩ :=
    GeneralCoverage.lowerWithTailCalls_ok_of_validated hSup.1 hNames
  obtain ⟨_, l', routed0, _, hT', hValPrep, hGuardPrep, hRoute0, _, hExpReady, _⟩ :=
    EncodeCoverage.prepared_then_routed_ok_of_validated hAcc hSup hResExt
  have hLEq : l' = lowered := Except.ok.inj (hT'.symm.trans hTail)
  subst l'
  have hLowEq : lowered = { raw with functions := raw.functions.map fun f => (TailCall.rewriteFunction f).1 } :=
    Except.ok.inj (hTail.symm.trans (Coverage.lowerWithTailCalls_eq_of_valid hLow hValRaw))
  -- Extract external imports of `raw` from `lowerWithClosureTargetFilter_ok_iff`
  obtain ⟨declared, externals, hRawFnsOk, hRawExtOk, _, _, hRawMod⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
  dsimp only [Option.map, Option.getD] at hRawFnsOk hRawExtOk hRawMod
  have hRawExtSpec : ∀ imp ∈ (raw.imports.filter (·.operation?.isNone)).toList,
      imp.moduleName ≠ "fir" ∧
      ∀ d, imp.declaration? = some d →
        suite.Report d imp.signature ∧ ResidentLinker.implements d imp.signature = true := by
    have hExtBack := genArrayFilterMapMMem hRawExtOk
    have hRawImpEq : raw.imports.filter (·.operation?.isNone) = externals := by
      apply Array.ext'
      rw [hRawMod]; unfold Fir.Wasm.loweredModule; dsimp only
      rw [Array.toList_filter, Array.toList_append, List.filter_append, ← Array.toList_filter,
        runtimeImports_filter_none, List.toList_toArray, List.nil_append]
      rw [List.filter_eq_self]; intro imp himp
      obtain ⟨decl, _, hDeclOk⟩ := hExtBack imp (Array.mem_toList_iff.mp himp)
      unfold Fir.Wasm.externalDeclarationRow at hDeclOk
      cases hV : decl.value with
      | code _ => simp [hV, pure, Except.pure] at hDeclOk
      | extern attr =>
          simp only [hV] at hDeclOk
          cases hEI : Fir.Wasm.externalImport decl with
          | error _ => simp [hEI, throw, throwThe, MonadExceptOf.throw] at hDeclOk
          | ok imp' =>
              simp only [hEI, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hDeclOk
              subst hDeclOk
              unfold Fir.Wasm.externalImport at hEI
              dsimp only at hEI
              cases hS : ({ params := decl.params.map (·.type), result := decl.type } : Fir.Wasm.ExternalTypes).signature with
              | error _ => simp [hS, Bind.bind, Except.bind] at hEI
              | ok sig => simp only [hS, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hEI; rw [← hEI]; rfl
    intro imp himp
    rw [hRawImpEq] at himp
    obtain ⟨decl, hDeclMem, hDeclOk⟩ := hExtBack imp (Array.mem_toList_iff.mp himp)
    unfold Fir.Wasm.externalDeclarationRow at hDeclOk
    cases hV : decl.value with
    | code _ => simp [hV, pure, Except.pure] at hDeclOk
    | extern attr =>
        simp only [hV] at hDeclOk
        cases hEI : Fir.Wasm.externalImport decl with
        | error _ => simp [hEI, throw, throwThe, MonadExceptOf.throw] at hDeclOk
        | ok imp' =>
            simp only [hEI, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hDeclOk
            subst hDeclOk
            unfold Fir.Wasm.externalImport at hEI
            dsimp only at hEI
            cases hS : ({ params := decl.params.map (·.type), result := decl.type } : Fir.Wasm.ExternalTypes).signature with
            | error _ => simp [hS, Bind.bind, Except.bind] at hEI
            | ok sig =>
                simp only [hS, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hEI
                subst hEI
                refine ⟨by dsimp only; decide, fun d hD => ?_⟩
                simp only [Import.declaration?, Option.some.injEq] at hD; subst hD
                have hOwned := hSuiteExterns decl hDeclMem attr hV
                have hRes := hResExt decl hDeclMem attr hV
                unfold Fir.Compiler.Contract.residentExtern Fir.Wasm.externalImport at hRes
                dsimp only at hRes
                rw [hS] at hRes
                simp only [Bind.bind, Except.bind, pure, Except.pure] at hRes
                exact ⟨ExtFamilySuite.report_of_resident hOwned hRes, hRes⟩
  let prep := BinaryNames.prepare lowered
  have hPrepExtEq : prep.imports.filter (·.operation?.isNone) = raw.imports.filter (·.operation?.isNone) := by
    have hLowImp : lowered.imports = raw.imports := by rw [hLowEq]
    unfold prep BinaryNames.prepare; dsimp only; split
    · exact congrArg (Array.filter (·.operation?.isNone)) hLowImp
    · rw [← hLowImp]; unfold bnRew; dsimp only
      apply Array.ext'; rw [Array.toList_filter, Array.toList_map, Array.toList_filter]
      induction lowered.imports.toList with
      | nil => rfl
      | cons imp tl ih =>
          rw [List.map_cons, List.filter_cons, List.filter_cons]
          cases hK : imp.key with
          | runtime op =>
              have h1 : imp.operation?.isNone = false := by simp [Import.operation?, hK]
              have h2 : ({ imp with key := .runtime (bnOp (fun n => (bnTable lowered)[n]?.getD n) op) } : Fir.Wasm.Import).operation?.isNone = false := rfl
              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ih]
          | external d =>
              have h1 : imp.operation?.isNone = true := by simp [Import.operation?, hK]
              simp only [h1, ↓reduceIte, ih]
  have hRawMem : raw.memory = none := by rw [hRawMod]; rfl
  have hRawData : raw.dataSegments = #[] := by rw [hRawMod]; rfl
  have hPrepMem : prep.memory = none := by unfold prep BinaryNames.prepare; dsimp only; split <;> simp [bnRew, hLowEq, hRawMem]
  have hPrepData : prep.dataSegments = #[] := by unfold prep BinaryNames.prepare; dsimp only; split <;> simp [bnRew, hLowEq, hRawData]
  have hPrepFnBin : ∀ fn ∈ prep.functions, ∃ n, fn.name = binaryName n := by
    intro fn hfn
    have hIn : fn.name ∈ prep.functions.toList.map Function.name := List.mem_map.mpr ⟨fn, Array.mem_toList_iff.mpr hfn, rfl⟩
    rw [BinaryNames.prepare_definitions lowered] at hIn
    obtain ⟨n, _, hEq⟩ := List.mem_map.mp hIn; exact ⟨n, hEq.symm⟩
  have hPrepExpBin : ∀ e ∈ prep.exports, ∃ n, e = binaryName n := by
    intro e he
    have hDef : ∀ n ∈ lowered.exports.toList, n ∈ lowered.functions.toList.map Function.name := fun n hn => by
      simpa [Array.toList_map] using Array.mem_toList_iff.mpr (ecExportsInFunctions (ecValidateModuleParts hValLow).1 n (Array.mem_toList_iff.mp hn))
    have hIn : e ∈ prep.exports.toList := Array.mem_toList_iff.mpr he
    rw [BinaryNames.prepare_exports lowered hDef] at hIn
    obtain ⟨n, _, hEq⟩ := List.mem_map.mp hIn; exact ⟨n, hEq.symm⟩
  -- Every initializer is a wire-renamed source function.
  have hInitInPrepFns : ∀ nm ∈ prep.initializers, nm ∈ prep.functions.map (·.name) := by
    intro nm hnm
    have hFactsP : ModuleShapeFacts prep := (moduleShapeFacts_iff prep).mp (ecValidateModuleParts hValPrep).1
    obtain ⟨sig, hSig, hParamsEmpty, _⟩ := hFactsP.initializersValid nm (Array.mem_toList_iff.mpr hnm)
    obtain ⟨hPImps, hPExtV, hPExtDisj⟩ := imports_and_validExtImps_of_validate prep hValPrep
      (fun imp himp => (hRawExtSpec imp (hPrepExtEq ▸ himp)).1)
    have hPFnNd := firstDuplicateIndexed?_none_nodup _ hFactsP.fnNamesNodup
    have ⟨_, hPIdxDecl, _⟩ := checkIndex_eq_of_rt_and_ext prep (prep.imports.filter (·.operation?.isNone))
      hPImps hPExtV.allOpNone hPExtV.declsNodup hPFnNd (fun d hd => (hPExtDisj d hd).1)
    rw [hPIdxDecl] at hSig
    cases hImpF : (prep.imports.filter (·.operation?.isNone)).find? (·.declaration? == some nm) with
    | some imp =>
        rw [hImpF] at hSig; injection hSig with hSigEq; subst hSigEq
        rw [← Array.find?_toList] at hImpF
        have hImpMem := List.mem_of_find?_eq_some hImpF
        have hD : imp.declaration? = some nm := beq_iff_eq.mp (List.find?_some (p := fun x : Fir.Wasm.Import => x.declaration? == some nm) hImpF)
        have route := ((hRawExtSpec imp (hPrepExtEq ▸ hImpMem)).2 nm hD).1
        exact absurd (Array.isEmpty_iff.mp hParamsEmpty) route.params
    | none =>
        rw [hImpF] at hSig
        cases hFnF : prep.functions.find? (·.name == nm) with
        | none => rw [hFnF] at hSig; cases hSig
        | some fn =>
            rw [← Array.find?_toList] at hFnF
            exact Array.mem_map.mpr ⟨fn, Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFnF),
              beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == nm) hFnF)⟩
  have hResNoFir : ∀ d sig, ResidentLinker.implements d sig = true →
      coreFamilyOfName d = 0 ∧ isFirSimpleName d = false := by
    intro d sig hImpl
    have hAll : (ResidentLinker.residentFamilies.all fun fam =>
        fam.1.all fun nm => (coreFamilyOfName nm == 0) && !isFirSimpleName nm) = true := by
      decide +kernel
    unfold ResidentLinker.implements ResidentLinker.residentSignature? at hImpl
    have hSome : (if ExternalRuntime.mathDeclarations.contains d then none
        else ResidentLinker.residentFamilies.findSome? fun x =>
          if x.1.contains d then x.2 d else none) = some sig := optSig_eq_of_beq _ _ hImpl
    split at hSome
    · cases hSome
    · have hMem : ∃ fam ∈ ResidentLinker.residentFamilies, d ∈ fam.1 := by
        have go : ∀ (l : List (Array Name × (Name → Option Signature))),
            l.findSome? (fun x => if x.1.contains d then x.2 d else none) = some sig →
            ∃ fam ∈ l, d ∈ fam.1 := by
          intro l
          induction l with
          | nil => intro h; cases h
          | cons fam rest ih =>
            intro h
            simp only [List.findSome?_cons] at h
            cases hC : fam.1.contains d with
            | true =>
              cases hS : fam.2 d with
              | none =>
                simp only [hC, hS, ↓reduceIte] at h
                obtain ⟨f, hf, hd⟩ := ih h
                exact ⟨f, List.mem_cons_of_mem _ hf, hd⟩
              | some _ => exact ⟨fam, List.mem_cons_self, Array.contains_iff_mem.mp hC⟩
            | false =>
              simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨f, hf, hd⟩ := ih h
              exact ⟨f, List.mem_cons_of_mem _ hf, hd⟩
        exact go ResidentLinker.residentFamilies hSome
      obtain ⟨fam, hFam, hd⟩ := hMem
      have hFamAll := List.all_eq_true.mp hAll fam hFam
      have hD := Array.all_eq_true'.mp hFamAll d hd
      have hPair := Bool.and_eq_true _ _ |>.mp hD
      exact ⟨beq_iff_eq.mp hPair.1, by simpa using hPair.2⟩
  have report : PanicCoverage.Inputs prep := ⟨hValPrep, hPrepMem, hPrepData,
    (fun imp himp => (hRawExtSpec imp (hPrepExtEq ▸ himp)).1),
    (fun imp himp eq => ((hRawExtSpec imp (hPrepExtEq ▸ himp)).2 `panicCore eq).1.panic),
    (fun imp himp eq => by
      have hNoFir := (hResNoFir _ _ ((hRawExtSpec imp (hPrepExtEq ▸ himp)).2 _ eq).2).2
      exact absurd hNoFir (by decide +kernel)),
    (fun imp himp => by
      have hOpNone : imp.operation?.isNone = true := by
        have h' := himp
        rw [Provider.externals, Array.toList_filter, List.mem_filter] at h'
        exact h'.2
      cases hK : imp.key with
      | runtime _ => simp [Import.operation?, hK] at hOpNone
      | external d =>
        have hD : imp.declaration? = some d := by simp [Import.declaration?, hK]
        have hNe := ((hRawExtSpec imp (hPrepExtEq ▸ himp)).2 d hD).1.params
        cases hE : imp.signature.params.isEmpty with
        | false => rfl
        | true => exact absurd (Array.isEmpty_iff.mp hE) hNe),
    (fun imp himp => by
      cases hD : imp.declaration? with
      | none => exact ⟨by simp, by simp, by simp⟩
      | some d =>
          have hInExt : imp ∈ (prep.imports.filter (·.operation?.isNone)).toList := by
            rw [Array.toList_filter, List.mem_filter]; refine ⟨Array.mem_toList_iff.mpr himp, ?_⟩
            cases hK : imp.key with | runtime _ => simp [Import.declaration?, hK] at hD | external _ => simp [Import.operation?, hK]
          obtain ⟨a, b, c⟩ := ((hRawExtSpec imp (hPrepExtEq ▸ hInExt)).2 d hD).1.clean
          exact ⟨fun h => a (Option.some.inj h), fun h => b (Option.some.inj h), fun h => c (Option.some.inj h)⟩),
    (fun fn hfn => by
      obtain ⟨n, hN⟩ := hPrepFnBin fn hfn; have hD := genBinaryNameDisjointAll n
      rw [hN]; exact ⟨hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2⟩),
    (fun e he => by obtain ⟨n, rfl⟩ := hPrepExpBin e he; exact (Symbol.binaryName_separate n).1),
    hInitInPrepFns⟩
  let installed := PanicCoverage.output prep
  have hInst : ResidentPanicReport.installFunctions { capacity := floorReportBytes } prep =
      .ok (installed, floorReportDescriptor) := report.install.1
  have hValInst : validateModule installed = .ok () := report.install.2
  have hGuardInst : AllInitializersHaveCacheGuard installed := report.guards hGuardPrep
  -- `CachedExport.route` succeeds on `installed`!
  let pubExports := (entries.map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  obtain ⟨routed, hRouteInst, hValR⟩ := RoutedCoverage.route_ok_of_valid_and_guard (entries := pubExports) hValInst hGuardInst
  have hRM := RoutedCoverage.route_preserves_metadata hRouteInst
  have hRME := genRoutePreservesExtra hRouteInst
  have remaining : ∀ imp ∈ (Provider.externals routed).toList,
      imp ∈ (Provider.externals raw).toList ∧ imp.declaration? ≠ some `panicCore := by
    intro imp himp
    unfold Provider.externals at himp
    rw [hRM.1] at himp
    obtain ⟨h,ne⟩ := report.remaining imp himp
    exact ⟨by unfold Provider.externals; rw [← hPrepExtEq]; exact h,ne⟩
  have hMemR : routed.memory = some ResidentRuntime.residentMemory := hRME.1
  have hDataR : routed.dataSegments = #[] := hRME.2.1.trans hPrepData
  have hRtOpsR : routed.runtimeOperations = installed.runtimeOperations := hRM.2.2.2.1
  have hCoreR : RoutedChecks prep installed routed entries := by
    rcases hCore with hCore | no
    · left
      have hCoreLow : CoreLinkableModule lowered := by rw [hLowEq]; exact hCore raw hLow
      have hCP := report.core (genCoreLinkableOfPrepare lowered hCoreLow)
      exact ⟨by rw [hRtOpsR]; exact hCP.1,
        by rw [hRME.2.2.1]; exact hCP.2.1,
        by rw [hRME.2.2.2]; exact hCP.2.2.1,
        by rw [hRME.2.2.2]; exact hCP.2.2.2⟩
    have surface := FirstFailure.preparedSurface hAcc hSup.1 hTail
    have src := FirstFailure.preparedSources hAcc hSup.1 hTail
    refine .inr ⟨m.program,?_,⟨?_,by rw [hRME.2.2.1]; exact src.dispatch,
      by rw [hRME.2.2.2]; exact src.descriptors,by rw [hRME.2.2.2]; exact src.captures⟩,?_⟩
    · intro op mem
      rw [hRtOpsR] at mem
      rcases report.origins op mem with h | rfl | rfl
      · exact surface op h
      all_goals
        refine ⟨?_,trivial,by intros; contradiction⟩
        simp only [EligibleOp, CoreLinkableRuntimeOp]
        <;> decide +kernel
    · intro op mem
      rw [hRtOpsR] at mem
      rcases report.origins op mem with h | rfl | rfl
      · exact src.ops op h
      all_goals trivial
    · intro k n early bad exc
      refine no k n ⟨lowered,hTail,early,?_⟩ exc
      change ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName)) prep = _
      unfold ResidentPanicReport.link
      simp only [hInst, Bind.bind, Except.bind, Except.mapError, pure, Except.pure]
      have hPolEq :
          { ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName) with
            publicExports :=
              (ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName)).publicExports.map
                (·.push ResidentPanicReport.resetName) } =
          closedReportPolicy prep entries := rfl
      rw [hPolEq, bad]
  -- `CacheGlobalsBacked routed`
  have hStrictLow : ∀ f ∈ lowered.functions, genStrictCache lowered.initializers f.body f.body := by
    intro f hf; rw [hLowEq] at hf ⊢; obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    exact genStrictCacheOfTailCall raw.initializers g (genStrictCacheOfLower hLow g hg)
  have hStrictPrep := genStrictCacheOfPrepare lowered hStrictLow
  have hStrictInst : ∀ f ∈ installed.functions, genStrictCache installed.initializers f.body f.body := by
    intro f hf; dsimp only [installed, PanicCoverage.output] at hf ⊢
    rcases Array.mem_append.mp hf with hP | hAR
    · exact hStrictPrep f hP
    · rcases PanicCoverage.additions_mem hAR with ⟨imp, _, rfl⟩ | rfl | rfl
      · rcases PanicCoverage.panicFunctionOf_body imp with hB | hB <;>
          rw [hB] <;> exact genStrictCacheOfNoGlobal _ _ _ (by decide +kernel)
      · exact genStrictCacheOfNoGlobal _ _ _ panicReport_noGlobalAccess.1
      · exact genStrictCacheOfNoGlobal _ _ _ panicReport_noGlobalAccess.2
  have hInstInitNd := firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff installed).mp (ecValidateModuleParts hValInst).1).initializersNodup
  have hCacheR : CacheGlobalsBacked routed := genCacheBackedOfRoute installed routed _ hInstInitNd hStrictInst hRouteInst
  have hInitBin : ∀ nm ∈ installed.initializers, ∃ n, nm = binaryName n := by
    intro nm hnm
    obtain ⟨fn, hFn, hNm⟩ := Array.mem_map.mp (hInitInPrepFns nm hnm)
    obtain ⟨n, hN⟩ := hPrepFnBin fn hFn
    exact ⟨n, hNm.symm.trans hN⟩
  have hInitsInFnsR : ∀ init ∈ routed.initializers.toList, init ∈ (routed.functions.map (·.name)).toList := by
    intro init hInit; rw [hRM.2.2.1] at hInit
    obtain ⟨fn, hFn, hNm⟩ := Array.mem_map.mp (hInitInPrepFns init (Array.mem_toList_iff.mp hInit))
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hFn
    have hII : i < installed.functions.size := by simp [installed, PanicCoverage.output]; omega
    obtain ⟨hIR, hRNm, _, _⟩ := hRM.2.2.2.2.2 i hII
    rw [Array.toList_map]; refine List.mem_map.mpr ⟨routed.functions[i]'hIR, Array.getElem_mem_toList hIR, ?_⟩
    rw [hRNm]; simp only [installed, PanicCoverage.output, Array.getElem_append_left hi, hAt, hNm]
  -- Track properties of every function in `routed.functions` via `route_fn_properties`
  let PFn (fn : Function) : Prop :=
    coreFamilyOfName fn.name = 0 ∧
    fn.name ≠ rlRewriteProbeName ∧
    suite.reserved fn.name = false ∧
    fn.name ∉ ResidentFallback.helperNames.toList ∧
    ((∀ b ∈ (ResidentArray.boundsFunctions none).toList, fn.name ≠ b.name) ∧
     (∀ r ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, fn.name ≠ r.name)) ∧
    (∀ f ∈ (#[ResidentPanicReport.appendFunction floorReportDescriptor,
              ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
              ResidentPanicReport.resetFunction floorReportDescriptor] : Array Function).toList,
      fn.name = f.name → fn = f) ∧
    ((fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
      fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
     (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
      fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false))
  have hArrNoPrefixed : ∀ (arr : Array (FVarId × AbiKind)) (tgt : FVarId),
      (∀ p ∈ arr, p.1.name.toString.startsWith "_fir_" = false ∧ p.1.name.toString.startsWith "inline" = false) →
      (tgt.name.toString.startsWith "_fir_" = true ∨ tgt.name.toString.startsWith "inline" = true) →
      arr.any (·.1 == tgt) = false := by
    intro arr tgt hArr hTgt; rw [Array.any_eq_false]; intro i hi hEq
    have hSW := hArr arr[i] (Array.getElem_mem hi); rw [beq_iff_eq.mp hEq] at hSW
    rcases hTgt with h1 | h2
    · rw [h1] at hSW; cases hSW.1
    · rw [h2] at hSW; cases hSW.2
  have noWriterR : ∀ f ∈ routed.functions, f.name ≠ ResidentPanicReport.appendBoundsName := by
    refine genRouteFnProps installed routed _ (fun f => f.name ≠ ResidentPanicReport.appendBoundsName)
      ?_ ?_ ?_ hRouteInst
    · intro f hf
      dsimp only [installed, PanicCoverage.output] at hf
      rcases Array.mem_append.mp hf with h | h
      · obtain ⟨n, hn⟩ := hPrepFnBin f h
        rw [hn]; exact (genBinaryNameDisjointAll n).2.2.2.2.2.2.1
      rcases PanicCoverage.additions_mem h with ⟨imp, hImp, rfl⟩ | rfl | rfl
      · obtain ⟨hExt, hIsPan⟩ := PanicCoverage.panicImports_mem_externals (Array.mem_toList_iff.mpr hImp)
        obtain ⟨_, nm, hD⟩ := PanicCoverage.isPanicImport_external hIsPan
        rw [PanicCoverage.panicFunctionOf_name hD]
        exact ((hRawExtSpec imp (hPrepExtEq ▸ hExt)).2 nm hD).1.clean.2.1
      · decide +kernel
      · decide +kernel
    · intro mod f nm slot kind _ h _ _; exact h
    · intro mod f nm _ _ _ _; exact (genFreshEvalDisj mod nm).2.2.2.2.2.2.1
  have hGuardedR : ∀ f ∈ routed.functions, NumericRefinement.Guarded f.body := by
    refine genRouteFnProps installed routed _ (fun f => NumericRefinement.Guarded f.body)
      ?_ ?_ ?_ hRouteInst
    · intro f hf
      dsimp only [installed, PanicCoverage.output] at hf
      rcases Array.mem_append.mp hf with h | h
      · refine NumericRefinement.guarded_prepare lowered ?_ f h
        intro g hg
        rw [hLowEq] at hg
        obtain ⟨v, hv, rfl⟩ := Array.mem_map.mp hg
        exact NumericRefinement.guarded_tail _ (NumericRefinement.guarded_lower hLow v hv)
      rcases PanicCoverage.additions_mem h with ⟨imp, _, rfl⟩ | rfl | rfl
      · rcases PanicCoverage.panicFunctionOf_body imp with hB | hB <;>
          rw [hB] <;> apply NumericRefinement.guarded_of_noEq <;> decide +kernel
      · apply NumericRefinement.guarded_of_noEq; decide +kernel
      · apply NumericRefinement.guarded_of_noEq; decide +kernel
    · intro mod f nm slot kind _ _ _ _
      apply NumericRefinement.guarded_of_noEq
      simp [CachedExport.loadBody, NumericRefinement.noEq]
    · intro mod f nm _ hf _ _
      exact hf
  have hLaterR : ∀ f ∈ routed.functions, Plan1Witness.Fresh f := by
    refine genRouteFnProps installed routed _ Plan1Witness.Fresh ?_ ?_ ?_ hRouteInst
    · intro f hf
      dsimp only [installed, PanicCoverage.output] at hf
      rcases Array.mem_append.mp hf with h | h
      · intro v hv
        have hLoc := BinaryNames.prepare_locals_separate lowered f h
        have pref := laterTemp_prefixed v hv
        exact ⟨hArrNoPrefixed f.params v hLoc.1 pref, hArrNoPrefixed f.locals v hLoc.2 pref⟩
      rcases PanicCoverage.additions_mem h with ⟨imp, _, rfl⟩ | rfl | rfl
      · intro v hv
        have pref := laterTemp_prefixed v hv
        exact ⟨hArrNoPrefixed _ v (PanicCoverage.panicFunctionOf_params_noPrefix imp) pref,
               by simp [PanicCoverage.panicFunctionOf_locals]⟩
      · apply Plan1Witness.fresh_of_unused; decide +kernel
      · apply Plan1Witness.fresh_of_unused; decide +kernel
    · intro mod f nm slot kind _ hf _ _ v hv
      exact ⟨(hf v hv).1, by simp⟩
    · intro mod f nm _ hf _ _
      exact hf
  have hRoutedFnAll : ∀ fn ∈ routed.functions, PFn fn := by
    have hObjPref : rrInlineGetTagObjectLocal.name.toString.startsWith "_fir_" = true ∨
        rrInlineGetTagObjectLocal.name.toString.startsWith "inline" = true :=
      lcCallSiteLocalsPrefixed .getTag (by decide +kernel) rrGetTagCallSiteRewrite
        (by change rrGetTagCallSiteRewrite ∈ #[rrGetTagCallSiteRewrite]; simp)
        (rrInlineGetTagObjectLocal, .tobject) (by decide +kernel)
    have hResPref : rrInlineGetTagResultLocal.name.toString.startsWith "_fir_" = true ∨
        rrInlineGetTagResultLocal.name.toString.startsWith "inline" = true :=
      lcCallSiteLocalsPrefixed .getTag (by decide +kernel) rrGetTagCallSiteRewrite
        (by change rrGetTagCallSiteRewrite ∈ #[rrGetTagCallSiteRewrite]; simp)
        (rrInlineGetTagResultLocal, .uint64) (by decide +kernel)
    have hBinNoSuite : ∀ n, suite.reserved (binaryName n) = false := fun n => by
      cases hB : suite.reserved (binaryName n) with
      | false => rfl
      | true => exact absurd rfl ((suite.reservedDisjoint hB).2.2.2.2.2.2.2.1 n)
    refine genRouteFnProps installed routed _ PFn ?_ ?_ ?_ hRouteInst
    · intro fn hfn; dsimp only [installed, PanicCoverage.output] at hfn
      rcases Array.mem_append.mp hfn with hP | hAR
      · obtain ⟨n, hN⟩ := hPrepFnBin fn hP
        have hD := genBinaryNameDisjointAll n
        have hLoc := BinaryNames.prepare_locals_separate lowered fn hP
        refine ⟨hN ▸ hD.1, hN ▸ hD.2.1, hN ▸ hBinNoSuite n, hN ▸ hD.2.2.1, ⟨hN ▸ hD.2.2.2.1, hN ▸ hD.2.2.2.2.1⟩, ?_, ?_⟩
        · intro f hf hEq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact absurd (hN.symm.trans hEq) hD.2.2.2.2.2.1
          · exact absurd (hN.symm.trans hEq) hD.2.2.2.2.2.2.1
          · exact absurd (hN.symm.trans hEq) hD.2.2.2.2.2.2.2
        · exact ⟨⟨hArrNoPrefixed fn.params _ hLoc.1 hObjPref, hArrNoPrefixed fn.locals _ hLoc.2 hObjPref⟩,
                 ⟨hArrNoPrefixed fn.params _ hLoc.1 hResPref, hArrNoPrefixed fn.locals _ hLoc.2 hResPref⟩⟩
      · rcases PanicCoverage.additions_mem hAR with ⟨imp, hImp, rfl⟩ | rfl | rfl
        · obtain ⟨hExt, hIsPan⟩ := PanicCoverage.panicImports_mem_externals (Array.mem_toList_iff.mpr hImp)
          obtain ⟨_, nm, hD⟩ := PanicCoverage.isPanicImport_external hIsPan
          have hSpec := (hRawExtSpec imp (hPrepExtEq ▸ hExt)).2 nm hD
          obtain ⟨hZero, hNoFir⟩ := hResNoFir nm imp.signature hSpec.2
          have hNmEq : (PanicCoverage.panicFunctionOf imp).name = nm := PanicCoverage.panicFunctionOf_name hD
          have hNeProbe : nm ≠ rlRewriteProbeName := by
            rcases hSpec.1 with (hRoute | ⟨rfl, _⟩) | ⟨rfl, _⟩
            · exact hRoute.safe.2.1
            · decide +kernel
            · decide +kernel
          refine ⟨hNmEq ▸ hZero,
            hNmEq ▸ hNeProbe,
            by rw [hNmEq]; cases hB : suite.reserved nm with
               | false => rfl
               | true => exact absurd ((suite.reservedDisjoint hB).2.2.2.2.2.2.2.2) (by simp [hNoFir]),
            by rw [hNmEq, fallback_helperNames_eq]; intro hIn
               simp only [List.mem_singleton] at hIn
               exact absurd (hIn ▸ hNoFir) (by decide +kernel),
            ⟨fun b hb hEq => by
               have hFirB : isFirSimpleName b.name = true := by
                 have hAll : ((ResidentArray.boundsFunctions none).toList.all fun x => isFirSimpleName x.name) = true := by
                   decide +kernel
                 exact List.all_eq_true.mp hAll b hb
               rw [hNmEq] at hEq; rw [← hEq, hNoFir] at hFirB; exact Bool.false_ne_true hFirB,
             fun r hr hEq => by
               have hFirR : isFirSimpleName r.name = true := by
                 have hAll : ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all
                     fun x => isFirSimpleName x.name) = true := by decide +kernel
                 exact List.all_eq_true.mp hAll r hr
               rw [hNmEq] at hEq; rw [← hEq, hNoFir] at hFirR; exact Bool.false_ne_true hFirR⟩,
            fun f hf hEq => by
              rw [hNmEq] at hEq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · exact absurd hEq hSpec.1.clean.1
              · exact absurd hEq hSpec.1.clean.2.1
              · exact absurd hEq hSpec.1.clean.2.2,
            ⟨⟨hArrNoPrefixed _ _ (PanicCoverage.panicFunctionOf_params_noPrefix imp) hObjPref,
              by simp [PanicCoverage.panicFunctionOf_locals]⟩,
             ⟨hArrNoPrefixed _ _ (PanicCoverage.panicFunctionOf_params_noPrefix imp) hResPref,
              by simp [PanicCoverage.panicFunctionOf_locals]⟩⟩⟩
        · refine ⟨coreFamilyOfName_zero_specials.2.1, by decide +kernel,
            by change suite.reserved ResidentPanicReport.appendName = false; cases hB : suite.reserved ResidentPanicReport.appendName with | false => rfl | true => exact absurd rfl (suite.reservedDisjoint hB).2.2.2.2.1,
            by decide +kernel,
            ⟨fun b hb => (bne_iff_ne.mp (List.all_eq_true.mp (by decide +kernel :
               ((ResidentArray.boundsFunctions none).toList.all fun b => b.name != ResidentPanicReport.appendName) = true) b hb)).symm,
             fun r hr => (bne_iff_ne.mp (List.all_eq_true.mp (by decide +kernel :
               ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all fun r => r.name != ResidentPanicReport.appendName) = true) r hr)).symm⟩,
            fun f hf hEq => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl <;> first | rfl | exact absurd hEq (by decide +kernel),
            ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩⟩
        · refine ⟨coreFamilyOfName_zero_specials.2.2.2.1, by decide +kernel,
            by change suite.reserved ResidentPanicReport.resetName = false; cases hB : suite.reserved ResidentPanicReport.resetName with | false => rfl | true => exact absurd rfl (suite.reservedDisjoint hB).2.2.2.2.2.2.1,
            by decide +kernel,
            ⟨fun b hb => (bne_iff_ne.mp (List.all_eq_true.mp (by decide +kernel :
               ((ResidentArray.boundsFunctions none).toList.all fun b => b.name != ResidentPanicReport.resetName) = true) b hb)).symm,
             fun r hr => (bne_iff_ne.mp (List.all_eq_true.mp (by decide +kernel :
               ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all fun r => r.name != ResidentPanicReport.resetName) = true) r hr)).symm⟩,
            fun f hf hEq => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl <;> first | rfl | exact absurd hEq (by decide +kernel),
            ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩⟩
    · intro mod fn nm slot kind _ hP hNmIn hFnNm
      obtain ⟨n, hBin⟩ := hInitBin nm hNmIn
      have hD := genBinaryNameDisjointAll n
      refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, ?_,
        ⟨⟨hP.2.2.2.2.2.2.1.1, by simp⟩, ⟨hP.2.2.2.2.2.2.2.1, by simp⟩⟩⟩
      intro f hf hEq
      have hNmEq : binaryName n = f.name := hBin.symm.trans (hFnNm.symm.trans hEq)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact absurd hNmEq hD.2.2.2.2.2.1
      · exact absurd hNmEq hD.2.2.2.2.2.2.1
      · exact absurd hNmEq hD.2.2.2.2.2.2.2
    · intro mod fn nm _ hP _ _
      have hFE := genFreshEvalDisj mod nm
      refine ⟨hFE.1, hFE.2.1, ?_, hFE.2.2.1, ⟨hFE.2.2.2.1, hFE.2.2.2.2.1⟩, ?_, hP.2.2.2.2.2.2⟩
      · cases hB : suite.reserved (ceFreshEvaluator mod nm) with
        | false => rfl
        | true =>
            have hFir := (suite.reservedDisjoint hB).2.2.2.2.2.2.2.2
            have hEvalShape : ceFreshEvaluator mod nm = Name.str .anonymous "_fir_evaluate" ∨
                ¬ ∃ s, ceFreshEvaluator mod nm = Name.str .anonymous s := by
              have hES : CachedExport.evaluateName nm = Name.str .anonymous "_fir_evaluate" ∨
                  ¬ ∃ s, CachedExport.evaluateName nm = Name.str .anonymous s := by
                unfold CachedExport.evaluateName
                have hMS : (`_fir_evaluate : Name).hasMacroScopes = false := rfl
                simp only [HAppend.hAppend, Append.append, Name.append, hMS]
                cases hM : nm.hasMacroScopes with
                | false =>
                    dsimp only [Name.appendCore]
                    cases nm with
                    | anonymous => exact Or.inl rfl
                    | str _ _ => exact Or.inr fun ⟨_, h⟩ => by cases h
                    | num _ _ => exact Or.inr fun ⟨_, h⟩ => by cases h
                | true =>
                    dsimp only
                    cases hSc : (extractMacroScopes nm).scopes with
                    | nil =>
                        simp only [MacroScopesView.review]
                        cases (extractMacroScopes nm).name with
                        | anonymous => exact Or.inl rfl
                        | str _ _ => exact Or.inr fun ⟨_, h⟩ => by cases h
                        | num _ _ => exact Or.inr fun ⟨_, h⟩ => by cases h
                    | cons sc ss =>
                        have hFoldlNum : ∀ (xs : List Nat) (p : Name) (k : Nat) (s : String),
                            List.foldl Name.mkNum (Name.mkNum p k) xs ≠ Name.str .anonymous s := by
                          intro xs; induction xs with
                          | nil => intro p k s h; cases h
                          | cons x rest ih => intro p k s h; exact ih (Name.mkNum p k) x s h
                        simp only [MacroScopesView.review]
                        exact Or.inr fun ⟨s, h⟩ => hFoldlNum ss _ sc s (by simpa only [List.foldl_cons] using h)
              unfold ceFreshEvaluator; dsimp only; split
              · exact hES
              · exact Or.inr fun ⟨_, h⟩ => by cases h
            rcases hEvalShape with hEq | hNotS
            · rw [hEq] at hFir; cases hFir
            · cases hE : ceFreshEvaluator mod nm with
              | anonymous => rw [hE] at hFir; cases hFir
              | num _ _ => rw [hE] at hFir; cases hFir
              | str p s =>
                  cases p with
                  | anonymous => exact absurd ⟨s, hE⟩ hNotS
                  | str _ _ => rw [hE] at hFir; cases hFir
                  | num _ _ => rw [hE] at hFir; cases hFir
      · intro f hf hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact absurd hEq hFE.2.2.2.2.2.1
        · exact absurd hEq hFE.2.2.2.2.2.2.1
        · exact absurd hEq hFE.2.2.2.2.2.2.2
  -- Discharge `linkModule_and_finalize_ok_of_ext_suite`!
  have hNoSuiteExpR : ∀ e ∈ routed.exports.toList, suite.reserved e = false := by
    intro e he; rw [hRM.2.1] at he; dsimp only [installed, PanicCoverage.output] at he
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
    rcases he with hP | rfl
    · obtain ⟨n, rfl⟩ := hPrepExpBin e (Array.mem_toList_iff.mp hP)
      cases hB : suite.reserved (binaryName n) with
      | false => rfl
      | true => exact absurd rfl ((suite.reservedDisjoint hB).2.2.2.2.2.2.2.1 n)
    · cases hB : suite.reserved ResidentPanicReport.resetName with
      | false => rfl
      | true => exact absurd rfl (suite.reservedDisjoint hB).2.2.2.2.2.2.1
  obtain ⟨pruned, final, hLinkModOk, hResOk⟩ :=
    linkModule_and_finalize_ok_of_ext_suite suite prep installed routed entries
      hEntriesNd hValInst hRouteInst hValR hCacheR hMemR hDataR
      (fun imp himp => (hRawExtSpec imp (remaining imp himp).1).1)
      (fun imp himp d he => ((hRawExtSpec imp (remaining imp himp).1).2 d he).1.route
        (fun eq => (remaining imp himp).2 (he.trans (congrArg some eq))))
      (by rw [hRtOpsR]; exact report.unchanged _ (by rintro (h | h) <;> cases h))
      (by rw [hRtOpsR]; exact report.unchanged _ (by rintro (h | h) <;> cases h)) hCoreR hInitsInFnsR
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).1)
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).2.1)
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).2.2.1)
      hNoSuiteExpR
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).2.2.2.1)
      (fun fn hfn => noWriterR fn (Array.mem_toList_iff.mp hfn))
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).2.2.2.2.1.2)
      (fun f hf c hc hEq => (hRoutedFnAll c (Array.mem_toList_iff.mp hc)).2.2.2.2.2.1 f hf hEq)
      (by
        rw [hRM.2.1]; dsimp only [installed, PanicCoverage.output]
        rw [Array.any_eq_false]; intro i hi hEqB
        have hEqMem := beq_iff_eq.mp hEqB
        have hMem := Array.getElem_mem hi
        rcases Array.mem_push.mp hMem with hP | hEq
        · obtain ⟨n, hN⟩ := hPrepExpBin _ hP; rw [hN] at hEqMem; exact (Symbol.binaryName_separate n).1 hEqMem
        · rw [hEq] at hEqMem; exact lcResetNeMem hEqMem)
      (fun e he => by
        rw [hRM.2.1]; dsimp only [installed, PanicCoverage.output]
        have hInR0 := (hExpReady e (Array.mem_toList_iff.mp he)).1
        have hInP : binaryName e ∈ prep.exports := (RoutedCoverage.route_preserves_metadata hRoute0).2.1 ▸ hInR0
        exact Array.mem_toList_iff.mpr (Array.mem_push.mpr (Or.inl hInP)))
      (by rw [hRM.2.1]; dsimp only [installed, PanicCoverage.output]; simp)
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).2.2.2.2.2.2)
      (fun fn hfn => hLaterR fn (Array.mem_toList_iff.mp hfn))
      (fun fn hfn => hGuardedR fn (Array.mem_toList_iff.mp hfn))
  have hLinkOk : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName))
      prep = .ok (final, floorReportDescriptor) := by
    unfold ResidentPanicReport.link
    simp only [hInst, Bind.bind, Except.bind, Except.mapError, pure, Except.pure]
    have hPolEq :
        { ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName) with
          publicExports :=
            (ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName)).publicExports.map
              (·.push ResidentPanicReport.resetName) } =
        closedReportPolicy prep entries := rfl
    rw [hPolEq, hLinkModOk]; dsimp only; rw [hResOk]
  have hPost := link_postconditions_of_ok hLinkOk
  refine ⟨raw, lowered, final, floorReportDescriptor, hLow, hTail, hLinkOk, hPost.1, hPost.2.1,
    by rw [hPost.2.2.1]; rfl,
    by rw [hPost.2.2.2.1]; simp, hPost.2.2.2.1, fun e he => (hPost.2.2.2.2.2 e he).1⟩

/-- **Stage 4 General External-Family Linking Coverage (`link_ok_of_providers_validated`):**
Every `Accepted ∧ ValidatedEntries` module whose imports are handled by the
report installer, the runtime tag step or an `ExtFamilySuite` (and whose lowered runtime ops satisfy `CoreLinkableModule`) links
cleanly through `ResidentPanicReport.link` into a validated, zero-import, zero-runtime-op
resident Wasm module with every requested `binaryName e` exported! -/
theorem link_ok_of_providers_validated
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.planned d.name ∨ d.name = TagCoverage.name ∨ d.name = `panicCore)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    ∃ raw lowered linked report,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare lowered) (entries.map binaryName))
        (BinaryNames.prepare lowered) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.runtimeOperations.isEmpty = true ∧
      linked.imports.all (·.operation?.isNone) = true ∧
      linked.imports = #[] ∧
      (∀ e ∈ entries, binaryName e ∈ linked.exports) :=
  link_ok_of_providers_checked suite hAcc hSup hEntriesNd hResExt hSuiteExterns (.inl hCore)

theorem link_ok_of_providers_accepted
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.planned d.name ∨ d.name = TagCoverage.name ∨ d.name = `panicCore)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    ∃ raw lowered linked report,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare lowered) (entries.map binaryName))
        (BinaryNames.prepare lowered) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.runtimeOperations.isEmpty = true ∧
      linked.imports.all (·.operation?.isNone) = true ∧
      linked.imports = #[] ∧
      (∀ e ∈ entries, binaryName e ∈ linked.exports) :=
  link_ok_of_providers_validated suite hAcc hSup hEntriesNd hResExt hSuiteExterns hCore

/-- **Stage 4 General External-Family `compileBinaryArtifact` Coverage (`compileBinaryArtifact_ok_of_providers_accepted`):**
Composes `link_ok_of_providers_accepted` with `EncodeCoverage.compileBinaryArtifact_of_linked_valid`.
For every `Accepted ∧ SupportedEntries` module whose `.extern` declarations are planned by `suite`
and whose lowered runtime ops satisfy `CoreLinkableModule`, `compileBinaryArtifact` either succeeds
with a validated closed binary artifact exporting every `binaryName e`, or returns the allowed
`binaryTooLargeError`. -/
theorem compileBinaryArtifact_ok_of_providers_accepted
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.planned d.name ∨ d.name = TagCoverage.name ∨ d.name = `panicCore)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    (∃ artifact,
      Fir.Compiler.Contract.compileBinaryArtifact m.program entries = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ Fir.Compiler.Contract.maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, Fir.Compiler.Contract.compileBinaryArtifact m.program entries =
      .error (Fir.Compiler.Contract.binaryTooLargeError n) := by
  obtain ⟨_, lowered, linked, report, _, hTail, hLink, hVal, hMem, hRtEmpty, hImpNone, hImpEmpty, hExp⟩ :=
    link_ok_of_providers_accepted suite hAcc hSup hEntriesNd hResExt hSuiteExterns hCore
  rcases EncodeCoverage.compileBinaryArtifact_of_linked_valid hTail hLink hVal hMem hRtEmpty hImpNone with
    ⟨artifact, hComp, hArtLinked, _, hSize⟩ | hTooLarge
  · left
    refine ⟨artifact, hComp, hArtLinked ▸ hVal, hArtLinked ▸ hImpEmpty, ?_, hArtLinked ▸ hMem, hSize,
      fun e he => hArtLinked ▸ hExp e he⟩
    rw [hArtLinked]
    exact Array.isEmpty_iff.mp hRtEmpty
  · exact Or.inr hTooLarge

/-- Specialization without an object-tag import. -/
theorem link_ok_of_report_accepted
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.planned d.name ∨ d.name = `panicCore)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    ∃ raw lowered linked report,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare lowered) (entries.map binaryName))
        (BinaryNames.prepare lowered) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.runtimeOperations.isEmpty = true ∧
      linked.imports.all (·.operation?.isNone) = true ∧
      linked.imports = #[] ∧
      (∀ e ∈ entries, binaryName e ∈ linked.exports) :=
  link_ok_of_providers_accepted suite hAcc hSup hEntriesNd hResExt
    (fun d hd a he => (hSuiteExterns d hd a he).imp_right Or.inr) hCore

/-- Binary coverage without an object-tag import. -/
theorem compileBinaryArtifact_ok_of_report_accepted
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.planned d.name ∨ d.name = `panicCore)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    (∃ artifact,
      Fir.Compiler.Contract.compileBinaryArtifact m.program entries = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ Fir.Compiler.Contract.maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, Fir.Compiler.Contract.compileBinaryArtifact m.program entries =
      .error (Fir.Compiler.Contract.binaryTooLargeError n) :=
  compileBinaryArtifact_ok_of_providers_accepted suite hAcc hSup hEntriesNd hResExt
    (fun d hd a he => (hSuiteExterns d hd a he).imp_right Or.inr) hCore

/-- Specialization to programs with no report import. -/
theorem link_ok_of_planned_accepted
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.planned d.name)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    ∃ raw lowered linked report,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare lowered) (entries.map binaryName))
        (BinaryNames.prepare lowered) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.runtimeOperations.isEmpty = true ∧
      linked.imports.all (·.operation?.isNone) = true ∧
      linked.imports = #[] ∧
      (∀ e ∈ entries, binaryName e ∈ linked.exports) :=
  link_ok_of_report_accepted suite hAcc hSup hEntriesNd hResExt
    (fun d hd a he => Or.inl (hSuiteExterns d hd a he)) hCore

/-- Binary coverage when every import is handled by the planner. -/
theorem compileBinaryArtifact_ok_of_planned_accepted
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.planned d.name)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    (∃ artifact,
      Fir.Compiler.Contract.compileBinaryArtifact m.program entries = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ Fir.Compiler.Contract.maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, Fir.Compiler.Contract.compileBinaryArtifact m.program entries =
      .error (Fir.Compiler.Contract.binaryTooLargeError n) :=
  compileBinaryArtifact_ok_of_report_accepted suite hAcc hSup hEntriesNd hResExt
    (fun d hd a he => Or.inl (hSuiteExterns d hd a he)) hCore

/-- Specialization to programs whose imports all use family slots. -/
theorem link_ok_of_general_ext_accepted
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.ownsDecl d.name = true)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    ∃ raw lowered linked report,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare lowered) (entries.map binaryName))
        (BinaryNames.prepare lowered) = .ok (linked, report) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.runtimeOperations.isEmpty = true ∧
      linked.imports.all (·.operation?.isNone) = true ∧
      linked.imports = #[] ∧
      (∀ e ∈ entries, binaryName e ∈ linked.exports) :=
  link_ok_of_planned_accepted suite hAcc hSup hEntriesNd hResExt
    (fun d hd a he => Or.inl (hSuiteExterns d hd a he)) hCore

/-- Binary coverage when every import uses a family slot. -/
theorem compileBinaryArtifact_ok_of_general_ext_accepted
    (suite : ExtFamilySuite)
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : ValidatedEntries m.program entries)
    (hEntriesNd : entries.toList.Nodup)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hSuiteExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      suite.ownsDecl d.name = true)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw) :
    (∃ artifact,
      Fir.Compiler.Contract.compileBinaryArtifact m.program entries = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ Fir.Compiler.Contract.maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, Fir.Compiler.Contract.compileBinaryArtifact m.program entries =
      .error (Fir.Compiler.Contract.binaryTooLargeError n) :=
  compileBinaryArtifact_ok_of_planned_accepted suite hAcc hSup hEntriesNd hResExt
    (fun d hd a he => Or.inl (hSuiteExterns d hd a he)) hCore

end Fir.Compiler.LinkCoverageGeneral
