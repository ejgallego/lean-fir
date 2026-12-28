import Batteries.Tactic.OpenPrivate
import FirTalos.HostedGeneralSimulation

/-!
# General Hosted Simulation: Internal Call Fallback

This module supplies internal-function lookup and erased-return call push and
return lemmas for the pre-tail simulation. Its obligation bridge leaves only
cache and external call cases to its caller.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private bind_success from FirTalos.HostedEntry
open private declarationNames_nodup from Fir.Wasm.Validate
open private NoFail noFail_pure noFail_bind noFail_need noFail_ensure noFail_arrayMapM
  noFail_scopeArg noFail_checkedValue from FirTalos.HostedBalancedRC
open private progress_of_runCode_or_fault directCall_progress_or_fault
  binderNamesUnique_let_step binderNamesUnique_jmp_step
  from FirTalos.HostedGeneralSimulation
open private check_let_tail_dc' from FirTalos.HostedDirectCallContract
open private filterMapM_exists_some filterMapM_names_nodup
  lowerDecl_name_eq lowerDecl_code_isSome array_findIdx?_of_mem_nodup
  validateFunction_checked
  from FirTalos.HostedDirectCall
open private list_mapM_getElem? filterMapM_source_of_mem findDecl_of_nameUnique_mem
  from FirTalos.HostedBackend
open private declaredParameterKinds? straightLineResultKind? erasedParameterTraversalFuel
  fvarUsesOnlyAtErasedParametersAux letValueUsesOnlyAtErasedParametersAux
  namedArgsUseOnlyAtErasedParametersAux argUsesOnlyAtErasedParameterAux
  parameterAcceptsErasedForwardingAux
  fvarForwardedToErasedParameterAux letValueForwardsToErasedParameterAux
  namedArgsForwardToErasedParameterAux
  from Fir.Wasm.Lower
open private bind_eq bindList from Fir.LeanIR.Spec.OwnershipParams
open private split_program from FirTalos.HostedContinuation
open private return_compiled return_adapted return_source from FirTalos.HostedReturn
open private Fir.LeanIR.Spec.RC.checkLet Fir.LeanIR.Spec.RC.checkFields
  from Fir.LeanIR.Spec.OwnershipCheck

/-! ## 1. Total `GeneralInternalFuncEntry` Builder for Pre-Tail-Call Lowered Modules -/

private theorem lowerWithClosureTargetFilter_fields
    {program : ImpureProgram} {closureTargets? : Option (Array Name)} {source : Fir.Wasm.Module}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter program closureTargets? = .ok source) :
    let caches := cachedDeclarationNames program
    let closureCands := closureTargets?.map fun names =>
      program.decls.filter fun target => names.contains target.name
    (∃ declared, program.decls.filterMapM
        (lowerDeclWithClosureCandidates program caches closureCands) = .ok declared ∧
      source.functions = declared ++
        applyFunctions program (closureCands.getD program.decls) declared) ∧
    source.initializers = caches := by
  obtain ⟨declared, _, rows, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp hLower
  exact ⟨⟨declared, rows, rfl⟩, rfl⟩

private theorem lowerWithClosureTargetFilter_imports_no_code_decl'
    {program : ImpureProgram} {closureTargets? : Option (Array Name)} {source : Fir.Wasm.Module}
    (hNames : program.NamesUnique)
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter program closureTargets? = .ok source)
    {d : Spec.Decl} {body : Spec.Code}
    (hMem : d ∈ program.decls) (hCode : d.value = .code body) :
    findImportTarget? source (.declaration d.name) = none := by
  obtain ⟨declared, extImps, _, hExt, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp hLower
  dsimp only [loweredModule]
  generalize declared ++ _ = fns
  unfold findImportTarget?
  dsimp only
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro idx hIdx
  have hFacts := Array.findIdx?_eq_some_iff_getElem.mp hIdx
  have hImpLt : idx < ((collectRuntimeOps fns).mapIdx runtimeImport ++ extImps).size := hFacts.1
  have hImpMem : ((collectRuntimeOps fns).mapIdx runtimeImport ++ extImps)[idx]'hImpLt ∈
      (collectRuntimeOps fns).mapIdx runtimeImport ++ extImps := Array.getElem_mem hImpLt
  have hMatch : (((collectRuntimeOps fns).mapIdx runtimeImport ++ extImps)[idx]'hImpLt).declaration? =
      some d.name := by simpa using hFacts.2.1
  rcases Array.mem_append.mp hImpMem with hRt | hEx
  · obtain ⟨k, hk, hEq⟩ := Array.mem_iff_getElem.mp hRt
    rw [Array.getElem_mapIdx] at hEq
    rw [← hEq] at hMatch
    simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?] at hMatch
  · have hExtList := congrArg (Functor.map Array.toList) hExt
    rw [Array.toList_filterMapM] at hExtList
    dsimp only [Functor.map, Except.map] at hExtList
    obtain ⟨d', hd'Mem, hd'Ok⟩ := filterMapM_source_of_mem hExtList (Array.mem_toList_iff.mpr hEx)
    cases hVal' : d'.value with
    | code _ => simp [externalDeclarationRow, hVal', pure, Except.pure] at hd'Ok
    | extern attr =>
        simp only [externalDeclarationRow, hVal'] at hd'Ok
        cases hEI : externalImport d' with
        | error _ => simp [hEI, throw, throwThe, MonadExceptOf.throw] at hd'Ok
        | ok imp' =>
            simp only [hEI, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hd'Ok
            subst imp'
            have hDeclName : d'.name = d.name := by
              unfold externalImport at hEI
              obtain ⟨_, _, hEI⟩ := bind_success hEI
              simp only [pure, Except.pure, Except.ok.injEq] at hEI
              rw [← hEI] at hMatch
              simpa [Fir.Wasm.Import.declaration?] using hMatch
            have hFind1 := findDecl_of_nameUnique_mem hNames hMem rfl
            have hFind2 := findDecl_of_nameUnique_mem hNames (Array.mem_toList_iff.mp hd'Mem) hDeclName
            rw [hFind1] at hFind2
            cases hFind2
            rw [hCode] at hVal'; cases hVal'

/-- A function of the module with the name of a declaration is a lowered
declaration of that name. -/
theorem lowerWithClosureTargetFilter_function_of_name
    {program : ImpureProgram} {closureTargets? : Option (Array Name)} {source : Fir.Wasm.Module}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter program closureTargets? = .ok source)
    {fn : Fir.Wasm.Function} (hFn : fn ∈ source.functions)
    {d : Spec.Decl} (hMem : d ∈ program.decls) (hName : fn.name = d.name) :
    ∃ d' ∈ program.decls, d'.name = d.name ∧
      lowerDeclWithClosureCandidates program (cachedDeclarationNames program)
        (closureTargets?.map fun names =>
          program.decls.filter fun target => names.contains target.name) d' = .ok (some fn) := by
  obtain ⟨declared, _, rows, _, fresh, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp hLower
  rcases Array.mem_append.mp hFn with hFn | hFn
  · obtain ⟨d', hd', row⟩ := Fir.Compiler.Coverage.filterMapM_source_of_mem rows hFn
    exact ⟨d', hd', (Fir.Compiler.Coverage.lowerDecl_success_name row).1.symm.trans hName, row⟩
  · have := Array.find?_eq_none.mp (applyFunctions_fresh fresh fn hFn) d hMem
    simp [hName] at this

private theorem lowerDeclWithClosureCandidates_name_eq
    {program : ImpureProgram} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)} {d : Spec.Decl} {fn : Fir.Wasm.Function}
    (h : lowerDeclWithClosureCandidates program caches closureCands d = .ok (some fn)) :
    fn.name = d.name := by
  unfold lowerDeclWithClosureCandidates at h
  cases hVal : d.value with
  | extern _ => simp [hVal, pure, Except.pure] at h
  | code body =>
      simp only [hVal] at h
      obtain ⟨_, _, h⟩ := bind_success h
      obtain ⟨_, _, h⟩ := bind_success h
      obtain ⟨_, _, h⟩ := bind_success h
      obtain ⟨_, _, h⟩ := bind_success h
      cases hEff : effectiveDeclarationResultKind? d with
      | some k =>
          simp only [hEff, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
            Option.some.injEq] at h
          rw [← h]
      | none =>
          simp only [hEff] at h
          cases hRK : resultKinds d.type with
          | error e => simp [hRK, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
          | ok rs =>
              simp only [hRK, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
                Option.some.injEq] at h
              rw [← h]

private theorem lowerDeclWithClosureCandidates_code_isSome
    {program : ImpureProgram} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)} {d : Spec.Decl} {body : Spec.Code}
    {ofn : Option Fir.Wasm.Function}
    (hCode : d.value = .code body)
    (h : lowerDeclWithClosureCandidates program caches closureCands d = .ok ofn) :
    ∃ fn, ofn = some fn ∧ fn.name = d.name := by
  unfold lowerDeclWithClosureCandidates at h
  simp only [hCode] at h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  cases hEff : effectiveDeclarationResultKind? d with
  | some k =>
      simp only [hEff, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at h
      exact ⟨_, h.symm, rfl⟩
  | none =>
      simp only [hEff] at h
      cases hRK : resultKinds d.type with
      | error e => simp [hRK, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | ok rs =>
          simp only [hRK, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at h
          exact ⟨_, h.symm, rfl⟩

private theorem lowerDeclWithClosureCandidates_params_and_body
    {program : ImpureProgram} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)} {d : Spec.Decl} {body : Spec.Code}
    {fn : Fir.Wasm.Function}
    (hNodup : (d.params.toList.map (·.fvarId.name)).Nodup)
    (hCode : d.value = .code body)
    (h : lowerDeclWithClosureCandidates program caches closureCands d = .ok (some fn)) :
    fn.params.toList.map Prod.fst = d.params.toList.map (·.fvarId) ∧
      compileCode
        { program := program
          localKinds := fn.params.toList ++ fn.locals.toList
          joins := []
          cachedDeclarations := caches
          closureCandidates? := closureCands } body = .ok fn.body := by
  unfold lowerDeclWithClosureCandidates at h
  simp only [hCode] at h
  obtain ⟨paramLocals, hParams, h⟩ := bind_success h
  obtain ⟨bodyLocals, _, h⟩ := bind_success h
  obtain ⟨bodyLocals', _, h⟩ := bind_success h
  obtain ⟨compiledBody, hComp, h⟩ := bind_success h
  have hFnShape : ∃ results, fn = {
      name := d.name
      params := paramLocals.reverse.toArray
      results
      locals := bodyLocals'.reverse.toArray
      body := compiledBody } := by
    cases hEff : effectiveDeclarationResultKind? d with
    | some k =>
        simp only [hEff, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
          Option.some.injEq] at h
        exact ⟨#[k], h.symm⟩
    | none =>
        simp only [hEff] at h
        cases hRK : resultKinds d.type with
        | error e => simp [hRK, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
        | ok rs =>
            simp only [hRK, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
              Option.some.injEq] at h
            exact ⟨rs, h.symm⟩
  obtain ⟨results, rfl⟩ := hFnShape
  have hParamNames : paramLocals.reverse.map Prod.fst = d.params.toList.map (·.fvarId) := by
    unfold addDeclarationParams at hParams
    rw [← Array.foldlM_toList] at hParams
    have go : ∀ (ps : List Spec.Param) (acc res : LocalKinds),
        (ps.map (·.fvarId.name)).Nodup →
        (∀ p ∈ ps, ∀ e ∈ acc, e.fst.name ≠ p.fvarId.name) →
        ps.foldlM (fun locals param => do
          let kind ← checkedDeclarationParamKind program d param
          return insertLocal locals param.fvarId kind) acc = .ok res →
        res.reverse.map Prod.fst = acc.reverse.map Prod.fst ++ ps.map (·.fvarId) := by
      intro ps
      induction ps with
      | nil =>
          intro acc res _ _ hFold
          simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hFold
          subst res; simp
      | cons p ps' ih =>
          intro acc res hNd hDisj hFold
          rw [List.foldlM_cons] at hFold
          obtain ⟨mid, hStep, hRest⟩ := bind_success hFold
          obtain ⟨k, _, hEq⟩ := bind_success hStep
          simp only [pure, Except.pure, Except.ok.injEq] at hEq
          subst mid
          have hFilt : acc.filter (fun entry => entry.fst.name != p.fvarId.name) = acc := by
            rw [List.filter_eq_self]
            intro e he
            exact bne_iff_ne.mpr (hDisj p List.mem_cons_self e he)
          have hNdCons : p.fvarId.name ∉ ps'.map (·.fvarId.name) ∧ (ps'.map (·.fvarId.name)).Nodup := by
            simpa only [List.map_cons, List.nodup_cons] using hNd
          have hInsEq : insertLocal acc p.fvarId k = (p.fvarId, k) :: acc := by
            simp [insertLocal, hFilt]
          rw [hInsEq] at hRest
          have hDisj' : ∀ q ∈ ps', ∀ e ∈ ((p.fvarId, k) :: acc), e.fst.name ≠ q.fvarId.name := by
            intro q hq e he
            rcases List.mem_cons.mp he with rfl | hAcc
            · intro hSame
              exact hNdCons.1 (hSame ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
            · exact hDisj q (List.mem_cons_of_mem p hq) e hAcc
          have hI := ih ((p.fvarId, k) :: acc) res hNdCons.2 hDisj' hRest
          simpa [List.reverse_cons, List.map_append, List.append_assoc] using hI
    simpa using go d.params.toList [] paramLocals hNodup (fun _ _ _ h => by cases h) hParams
  exact ⟨by simpa using hParamNames, by simpa using hComp⟩

private theorem lowerDeclWithClosureCandidates_results_of_type
    {program : ImpureProgram} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)} {d : Spec.Decl} {body : Spec.Code}
    {fn : Fir.Wasm.Function} {ty : ImpureType}
    (hCode : d.value = .code body)
    (hTy : ImpureType.ofExpr? d.type = some ty)
    (h : lowerDeclWithClosureCandidates program caches closureCands d = .ok (some fn)) :
    (ty = .void → fn.results = #[]) ∧
    (ty = .erased → fn.results = #[.erased]) ∧
    (ty ≠ .void → fn.results.size = 1) := by
  unfold lowerDeclWithClosureCandidates at h
  simp only [hCode] at h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  have hAbiEq : Fir.Wasm.abiKind? d.type = .ok (Fir.Wasm.impureTypeToAbiKind? ty) :=
    Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type ty hTy
  refine ⟨?_, ?_, ?_⟩
  · intro hVoid
    subst hVoid
    have hEff : effectiveDeclarationResultKind? d = none := by
      simp [effectiveDeclarationResultKind?, hAbiEq, Fir.Wasm.impureTypeToAbiKind?]
    have hRK : resultKinds d.type = .ok #[] := by
      simp [resultKinds, hAbiEq, Fir.Wasm.impureTypeToAbiKind?, pure, Except.pure, Bind.bind, Except.bind]
    simp only [hEff, hRK, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
      Option.some.injEq] at h
    rw [← h]
  · intro hEr
    subst hEr
    have hEff : effectiveDeclarationResultKind? d = some .erased := by
      simp [effectiveDeclarationResultKind?, hAbiEq, Fir.Wasm.impureTypeToAbiKind?]
    simp only [hEff, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
      Option.some.injEq] at h
    rw [← h]
  · intro hNotVoid
    cases hEff : effectiveDeclarationResultKind? d with
    | some k =>
        simp only [hEff, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
          Option.some.injEq] at h
        rw [← h]; rfl
    | none =>
        have hSome : ∃ k, Fir.Wasm.impureTypeToAbiKind? ty = some k := by
          cases ty with
          | void => exact False.elim (hNotVoid rfl)
          | object => exact ⟨.object, rfl⟩
          | tagged => exact ⟨.tagged, rfl⟩
          | tobject => exact ⟨.tobject, rfl⟩
          | erased => exact ⟨.erased, rfl⟩
          | scalar s => cases s <;> exact ⟨_, rfl⟩
        obtain ⟨k, hk⟩ := hSome
        have hRK : resultKinds d.type = .ok #[k] := by
          simp [resultKinds, hAbiEq, hk, pure, Except.pure, Bind.bind, Except.bind]
        simp only [hEff, hRK, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
          Option.some.injEq] at h
        rw [← h]; rfl

/-- Total `GeneralInternalFuncEntry` constructor for ANY non-`.void` `.code`
declaration in ANY pre-tail-call lowered module
(`Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic`,
which includes `Fir.Wasm.lower mod.program = .ok art.symbolic` when `closureTargets? = none`). -/
theorem internalFuncEntry_of_lower
    {mod : Spec.Module} {art : HostedArtifact}
    {closureTargets? : Option (Array Name)}
    {d : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (hMem : d ∈ mod.program.decls)
    (hCode : d.value = .code body)
    (hTy : ImpureType.ofExpr? d.type = some ty)
    (hNotVoid : ty ≠ .void) :
    Nonempty (GeneralInternalFuncEntry mod art
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names =>
        mod.program.decls.filter fun target => names.contains target.name)
      d body) := by
  let caches := cachedDeclarationNames mod.program
  let closureCands := closureTargets?.map fun names =>
    mod.program.decls.filter fun target => names.contains target.name
  have names := (Spec.checkModule_sound hChecked).typed.names
  obtain ⟨declared, hRows, hFns⟩ := (lowerWithClosureTargetFilter_fields hLower).1
  have hRowsList : mod.program.decls.toList.filterMapM
      (lowerDeclWithClosureCandidates mod.program caches closureCands) =
      .ok declared.toList := by
    rw [← Array.toList_filterMapM, hRows]; rfl
  obtain ⟨ob, hLowerD, hInFns⟩ := filterMapM_exists_some hRowsList (Array.mem_toList_iff.mpr hMem)
  obtain ⟨fnSym, rfl, hNameEq⟩ := lowerDeclWithClosureCandidates_code_isSome hCode hLowerD
  have hFnMem : fnSym ∈ art.symbolic.functions := by
    rw [hFns]; exact Array.mem_append_left _ (Array.mem_toList_iff.mp (hInFns fnSym rfl))
  obtain ⟨idx, hIdxLt, hIdxEq⟩ := Array.mem_iff_getElem.mp hFnMem
  have hSymAt : art.symbolic.functions[idx]? = some fnSym := by
    rw [Array.getElem?_eq_getElem hIdxLt, hIdxEq]
  have hFnNamesNodup : (art.symbolic.functions.toList.map (·.name)).Nodup := by
    have hAll := declarationNames_nodup hValid
    rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hAll
    exact hAll.2.1
  have hUniqueName : ∀ j y, art.symbolic.functions[j]? = some y →
      (y.name == d.name) = true → j = idx := by
    intro j y hAtJ hEqName
    have hYName : y.name = d.name := beq_iff_eq.mp hEqName
    have hAtIdx : (art.symbolic.functions.toList.map (·.name))[idx]? = some d.name := by
      simp [hSymAt, hNameEq]
    have hAtJ' : (art.symbolic.functions.toList.map (·.name))[j]? = some d.name := by
      simp [hAtJ, hYName]
    have hLtJ : j < (art.symbolic.functions.toList.map (·.name)).length :=
      (List.getElem?_eq_some_iff.mp hAtJ').1
    have hLtI : idx < (art.symbolic.functions.toList.map (·.name)).length :=
      (List.getElem?_eq_some_iff.mp hAtIdx).1
    have hEqElem : (art.symbolic.functions.toList.map (·.name))[j]'hLtJ =
        (art.symbolic.functions.toList.map (·.name))[idx]'hLtI := by
      have h1 := List.getElem?_eq_getElem hLtJ
      have h2 := List.getElem?_eq_getElem hLtI
      rw [h1] at hAtJ'; rw [h2] at hAtIdx
      exact Option.some.inj (hAtJ'.trans hAtIdx.symm)
    exact Fin.mk.inj (List.nodup_iff_injective_getElem.mp hFnNamesNodup
      (a₁ := ⟨j, hLtJ⟩) (a₂ := ⟨idx, hLtI⟩) hEqElem)
  have hFindIdx : art.symbolic.functions.findIdx? (·.name == d.name) = some idx :=
    array_findIdx?_of_mem_nodup hSymAt (by simp [hNameEq]) hUniqueName
  have hNoImport : findImportTarget? art.symbolic (.declaration d.name) = none :=
    lowerWithClosureTargetFilter_imports_no_code_decl' names hLower hMem hCode
  have hCallId : callIndex? art.symbolic (.declaration d.name) =
      some (art.symbolic.imports.size + idx) := by
    simp [callIndex?, hNoImport, findFunctionTarget?, hFindIdx, Option.orElse]
  have adapted := art.adaptedFromSource
  have impCount := adapt_preserves_import_count adapted
  have hNoWasmImp : art.adapted.wasmModule.imports[art.symbolic.imports.size + idx]? = none := by
    apply List.getElem?_eq_none
    rw [impCount]; omega
  obtain ⟨wasmFns, hMapped, hLayout⟩ := adapt_preserves_module_layout adapted
  have hAtList : art.symbolic.functions.toList[idx]? = some fnSym := by simpa using hSymAt
  obtain ⟨fWasm, hWasmAt, hAdaptFn⟩ := list_mapM_getElem? hMapped hAtList
  have hFuncAt : art.adapted.wasmModule.funcs[idx]? = some fWasm := by
    rw [hLayout]; exact hWasmAt
  have hFoundD : mod.program.findDecl? d.name = some d := findDecl_of_nameUnique_mem names hMem rfl
  have hNodupD := checkedModule_declarationParams_nodup hChecked hFoundD
  obtain ⟨hParamOrder, hCompiled⟩ := lowerDeclWithClosureCandidates_params_and_body hNodupD hCode hLowerD
  have hResSz : fnSym.results.size = 1 :=
    (lowerDeclWithClosureCandidates_results_of_type hCode hTy hLowerD).2.2 hNotVoid
  have hFnAdapt := hAdaptFn
  unfold FirTalos.function at hFnAdapt
  obtain ⟨calleeProg, hEmitted, hWasmEq⟩ := bind_success hFnAdapt
  simp only [pure, Except.pure, Except.ok.injEq] at hWasmEq
  have hBodyEq : fWasm.body = calleeProg ++ functionTerminal art.symbolic fnSym := by
    rw [← hWasmEq]
  have hNumParams : fWasm.numParams = d.params.size := by
    have hLen := congrArg List.length hParamOrder
    simp only [List.length_map, Array.length_toList] at hLen
    rw [← hWasmEq]
    simp [Wasm.Function.numParams, hLen]
  have hResultsLen : fWasm.results.length = 1 := by
    rw [← hWasmEq]; simpa using hResSz
  have hValidated : ∃ flow, checkInstructions (fnCheckContext art.symbolic fnSym)
      (some []) fnSym.body = .ok flow :=
    validateFunction_checked hValid hFnMem
  exact ⟨{
    idx, fnSym, fWasm, calleeProg,
    nameEq := hNameEq, symAt := hSymAt, findIdx := hFindIdx,
    noImport := hNoImport, callId := hCallId, noWasmImport := hNoWasmImp,
    funcAt := hFuncAt, lowered := hLowerD, adaptedFn := hAdaptFn,
    compiled := hCompiled, emitted := hEmitted, bodyEq := hBodyEq,
    paramOrder := hParamOrder, numParams := hNumParams,
    resultsLen := hResultsLen, validated := hValidated }⟩

/-- Total `internalFunc?` lookup for any pre-tail-call lowered module:
returns `some entry` for every non-`.void` `.code` declaration, and `none` ONLY
for `.void`-returning declarations (which are vacuous at `.let` by `voidCallee_impossible_at_let`). -/
noncomputable def internalFuncOfLower
    {mod : Spec.Module} {art : HostedArtifact}
    {closureTargets? : Option (Array Name)}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ()) :
    ∀ (d : Spec.Decl) (body : Spec.Code),
      d ∈ mod.program.decls → d.value = .code body →
      Option (GeneralInternalFuncEntry mod art
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names =>
          mod.program.decls.filter fun target => names.contains target.name)
        d body) :=
  fun d _body hMem hCode =>
    match hTy : ImpureType.ofExpr? d.type with
    | none => none
    | some ty =>
        if hNotVoid : ty ≠ .void then
          some (Classical.choice
            (internalFuncEntry_of_lower hChecked hLower hValid hMem hCode hTy hNotVoid))
        else
          none

/-- Disjunct 4a (`calleeTy = .void`) is vacuous at any `.let d tail` with `.fap callee args`
in a lowered, validated module: a `.void` callee lowers with `fnSym.results = #[]`, so
`.call (.declaration callee)` followed by `.localSet d.fvarId` fails symbolic stack validation. -/
theorem voidCallee_impossible_at_let
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names =>
        mod.program.decls.filter fun target => names.contains target.name)
      CustomFrame budgetGuard input init am0 initial reuse)
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hCalleeCode : calleeDecl.value = .code calleeBody)
    (hCalleeVoid : ImpureType.ofExpr? calleeDecl.type = some .void) :
    False := by
  let caches := cachedDeclarationNames mod.program
  let closureCands := closureTargets?.map fun names =>
    mod.program.decls.filter fun target => names.contains target.name
  have hCalleeMem : calleeDecl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some hFind
  have hCalleeName : calleeDecl.name = callee := by
    have hP := Array.find?_some hFind; simpa using hP
  have names := (Spec.checkModule_sound hChecked).typed.names
  obtain ⟨declared, hRows, hFns⟩ := (lowerWithClosureTargetFilter_fields hLower).1
  have hRowsList : mod.program.decls.toList.filterMapM
      (lowerDeclWithClosureCandidates mod.program caches closureCands) =
      .ok declared.toList := by
    rw [← Array.toList_filterMapM, hRows]; rfl
  obtain ⟨ob, hLowerD, hInFns⟩ := filterMapM_exists_some hRowsList (Array.mem_toList_iff.mpr hCalleeMem)
  obtain ⟨fnSym, rfl, hNameEq⟩ := lowerDeclWithClosureCandidates_code_isSome hCalleeCode hLowerD
  have hFnMem : fnSym ∈ art.symbolic.functions := by
    rw [hFns]; exact Array.mem_append_left _ (Array.mem_toList_iff.mp (hInFns fnSym rfl))
  have hResEmpty : fnSym.results = #[] :=
    (lowerDeclWithClosureCandidates_results_of_type hCalleeCode hCalleeVoid hLowerD).1 rfl
  have hNoImp : findImportTarget? art.symbolic (.declaration callee) = none := by
    rw [← hCalleeName]
    exact lowerWithClosureTargetFilter_imports_no_code_decl' names hLower hCalleeMem hCalleeCode
  have hSig : (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels).callSignature?
      (.declaration callee) = some fnSym.signature := by
    rw [← hCalleeName]
    exact fnCheckContextWithLabels_callSignature?_decl hValid (hCalleeName ▸ hNoImp) hFnMem hNameEq
  have hComp := st.compiled; rw [hBody] at hComp
  obtain ⟨valCode, restCode, hValComp, _, hCodeEq⟩ := compileCode_let_inv hComp
  unfold compileLetValue at hValComp
  obtain ⟨_, _, hValComp⟩ := bind_success hValComp
  rw [hVal] at hValComp; dsimp only at hValComp
  simp only [hFind, hEmptyArgs, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hValComp
  obtain ⟨⟨argCode, argKinds⟩, hArgsComp, hValEq⟩ := bind_success hValComp
  simp only [pure, Except.pure, Except.ok.injEq] at hValEq
  have hArgsAll := compileDeclarationArguments_all_declArgInst hArgsComp
  have hNodupCallee := checkedModule_declarationParams_nodup hChecked hFind
  have hParamOrder := (lowerDeclWithClosureCandidates_params_and_body hNodupCallee hCalleeCode hLowerD).1
  have hParamsSz : fnSym.signature.params.size = calleeDecl.params.size := by
    have hO := congrArg List.length hParamOrder
    simp [Function.signature] at hO ⊢; exact hO
  have hArgsLen : argCode.length = calleeDecl.params.size := by
    unfold compileDeclarationArguments at hArgsComp
    by_cases hNe : (args.size != calleeDecl.params.size) = true
    · simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hArgsComp
    · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hArgsComp
      have hRawSize : args.size = calleeDecl.params.size := by simpa [bne_iff_ne] using hNe
      have goLen : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction)
          (ak ok : Array AbiKind),
          prs.foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
            let expected ← checkedDeclarationParamKind mod.program calleeDecl pair.fst
            let (argument, actual) ← compileDeclarationArgument st.ctx pair.fst pair.snd
            unless actual.leanCompatible expected do
              throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
            return (acc.1 ++ argument, acc.2.push actual)) (ac, ak) = .ok (oc, ok) →
          oc.length = ac.length + prs.length := by
        intro prs; induction prs with
        | nil => intro ac oc ak ok h; simp [pure, Except.pure] at h; obtain ⟨rfl, _⟩ := h; simp
        | cons pr prs' ih =>
            intro ac oc ak ok h; rw [List.foldlM_cons] at h
            obtain ⟨m, hm, hr⟩ := bind_success h
            obtain ⟨exp', _, hm⟩ := bind_success hm
            obtain ⟨⟨c1, k1⟩, hComp1, hm⟩ := bind_success hm
            by_cases hC' : k1.leanCompatible exp' = true
            · simp only [hC', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm; subst m
              have h1Len : c1.length = 1 := by
                obtain ⟨_, rfl, _⟩ := compileDeclarationArgument_shape hComp1; rfl
              have hRestL := ih _ _ _ _ hr
              simp [h1Len] at hRestL; simp only [List.length_cons]; omega
            · simp [hC', throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hm
      rw [← Array.foldlM_toList] at hArgsComp
      have hL := goLen (calleeDecl.params.zip args).toList [] argCode #[] argKinds hArgsComp
      simp [Array.toList_zip, hRawSize] at hL; exact hL
  have hVal0 := st.validated
  rw [hCodeEq, ← hValEq] at hVal0
  have hValAssoc : checkInstructions
      (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels) (some [])
      (argCode ++ ([.call (.declaration callee), .localSet d.fvarId] ++ restCode)) =
      .ok st.curFlow := by
    simpa [List.append_assoc] using hVal0
  rw [checkInstructions_append] at hValAssoc
  obtain ⟨fArgs, hFArgs, hRest⟩ := bind_success hValAssoc
  obtain ⟨fTail, hFTail, _⟩ := bind_success hRest
  obtain ⟨ks, hLenKs, hFallArgs⟩ := checkInstructions_declArgs_push hArgsAll [] fArgs hFArgs
  rw [hFallArgs] at hFTail
  simp only [List.nil_append] at hFTail
  obtain ⟨fCall, fSetRest, hFCall, hFSetRest, _⟩ := checkInstructions_cons_ok hFTail
  rw [symbolicValidatorCall, hSig] at hFCall
  simp only [Option.mapM, Bind.bind, Except.bind, Functor.map, Except.map, pure, Except.pure] at hFCall
  cases hPop : popKinds (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels).function.name
      ks fnSym.signature.params.toList with
  | error _ => simp [hPop] at hFCall
  | ok popped =>
      simp only [hPop, Except.ok.injEq] at hFCall
      have hPopNil : popped = [] := by
        have hSub : ks.length - fnSym.signature.params.toList.length = 0 := by
          simp only [Array.length_toList, hParamsSz, hLenKs, hArgsLen]; omega
        unfold popKinds at hPop
        split at hPop
        · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hPop
        · simp only [pure, Except.pure, Bind.bind, Except.bind] at hPop
          split at hPop
          · simp only [Except.ok.injEq] at hPop
            rw [← hPop, hSub]; rfl
          · simp [throw, throwThe, MonadExceptOf.throw] at hPop
      rw [← hFCall] at hFSetRest
      simp only [hPopNil, Function.signature, hResEmpty, Array.toList_empty, List.append_nil] at hFSetRest
      obtain ⟨fSet, _, hFSet, _, _⟩ := checkInstructions_cons_ok hFSetRest
      rw [symbolicValidatorLocalSet] at hFSet
      cases hLk : (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels).localKind? d.fvarId with
      | none => simp [hLk] at hFSet
      | some ky =>
          simp [hLk, popKinds, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFSet

/-! ## 2. Unconditional Discharges of Disjunct 2, Disjunct 3a, and Disjunct 5a -/

/-- **Disjunct 2** (`(mod.metaOf callee).initClass ≠ .regular`, with `args.isEmpty = false`)
is unconditionally discharged as `.sourceFault` with ZERO extra hypotheses! -/
theorem nonRegular_fap_sourceFault
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial reuse)
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {calleeDecl : Spec.Decl}
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hNotReg : (mod.metaOf callee).initClass ≠ .regular) :
    Nonempty (GeneralStepOutcome st) := by
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hProg1 : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
    apply progress_of_runCode_or_fault hSrcAt
    simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
    exact noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_arrayMapM (noFail_scopeArg st.sc) args) fun _ =>
        noFail_pure _
  rcases hProg1 with ⟨next1, hStep1⟩ | hFault1
  · have hRun1 : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
        ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) = .ok next1 := by
      unfold Spec.step Spec.advance at hStep1; dsimp only at hStep1
      cases hR : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
          ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) with
      | error e => rw [hR] at hStep1; cases e <;> simp [Bind.bind, Except.bind] at hStep1
      | ok m =>
          rw [hR] at hStep1
          simp only [Bind.bind, Except.bind, pure, Except.pure, Sum.inr.injEq] at hStep1
          subst m; rfl
    simp only [Spec.runCode, Spec.evalLet, hVal] at hRun1
    obtain ⟨tDecl, _, hRun1⟩ := bind_success hRun1
    obtain ⟨rawVals, hRaw, hRun1⟩ := bind_success hRun1
    simp only [pure, Except.pure, Except.ok.injEq] at hRun1
    subst next1
    have hRawNonEmpty : rawVals.isEmpty = false := by
      have hSz : args.size = rawVals.size := by
        rw [Array.mapM_eq_mapM_toList] at hRaw
        cases hL : args.toList.mapM st.sc.arg with
        | error _ => simp [hL] at hRaw
        | ok zs =>
            simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hRaw
            subst rawVals
            have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)),
                xs.mapM st.sc.arg = .ok ys → xs.length = ys.length := by
              intro xs; induction xs with
              | nil => intro ys h; simp [pure, Except.pure] at h; subst ys; rfl
              | cons _ _ ih =>
                  intro ys h; rw [List.mapM_cons] at h
                  obtain ⟨_, _, h⟩ := bind_success h
                  obtain ⟨vs, hVs, hEq⟩ := bind_success h
                  simp only [pure, Except.pure, Except.ok.injEq] at hEq
                  subst ys; simp [ih vs hVs]
            simpa using go args.toList zs hL
      simp only [Array.isEmpty, decide_eq_false_iff_not] at hEmptyArgs ⊢
      omega
    have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) =
        .inr ⟨.call callee rawVals, .bind st.sc d.fvarId tDecl tail :: st.sFrames, st.rt⟩ := by
      rw [Spec.atTime, hSrcAt]; exact hStep1
    have hWrong2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 2) = .inl (.goesWrong st.rt.trace) := by
      rw [Spec.atTime, hAt1]
      unfold Spec.step Spec.advance Spec.invoke
      dsimp only
      rw [hFind]
      simp only [Spec.need, Bind.bind, Except.bind]
      cases hBind : Spec.bindParams [] calleeDecl.params rawVals with
      | error err =>
          cases err with
          | invalid => rfl
          | failure why =>
              -- `bindParams` never throws `.failure`
              exfalso
              have hNoFail : ∀ (ps : Array Spec.Param) (vs : Array (Spec.Value .bits32)),
                  Spec.bindParams [] ps vs ≠ .error (.failure why) := by
                intro ps vs
                unfold Spec.bindParams
                refine noFail_bind (noFail_ensure _ _) (fun _ => ?_) why
                dsimp only; rw [← Array.forIn_toList]
                refine noFail_bind ?_ (fun _ => noFail_pure _)
                generalize ps.toList = l; generalize Std.toStream vs = s; generalize ([] : Spec.Env .bits32) = env
                induction l generalizing env s with
                | nil => rw [List.forIn_nil]; exact noFail_pure _
                | cons hd tl ih =>
                    rw [List.forIn_cons]; dsimp only
                    cases hN : Std.Stream.next? s with
                    | none => simp only [pure_bind]; exact noFail_pure _
                    | some pair =>
                        rcases pair with ⟨v, s'⟩
                        dsimp only; simp only [bind_assoc, pure_bind]
                        exact noFail_bind (noFail_need _) fun t =>
                          noFail_bind (noFail_checkedValue v t) fun v' =>
                            ih s' ((hd.fvarId, v') :: env)
              exact hNoFail calleeDecl.params rawVals hBind
      | ok env =>
          dsimp only
          cases hTy : ImpureType.ofExpr? calleeDecl.type with
          | none => simp
          | some resTy =>
              dsimp only
              cases hClass : (mod.metaOf callee).initClass with
              | regular => exact False.elim (hNotReg hClass)
              | simpleGround =>
                  simp [hRawNonEmpty, Spec.ensure]
              | closedLazy =>
                  simp [hRawNonEmpty, Spec.ensure]
              | ioInit =>
                  simp [hRawNonEmpty, Spec.ensure]
              | initEffect =>
                  simp [Spec.ensure]
              | moduleInit =>
                  simp [Spec.ensure]
    exact ⟨.sourceFault (st.n + 2) st.rt.trace hWrong2 rfl⟩
  · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault1 rfl⟩

/-- **Disjunct 3a** (`ImpureType.ofExpr? d.type = some .void`) is unconditionally
vacuous under `st.compiled` (`compileLetValue` fails on `.void` for `.fap`)! -/
theorem voidLet_fap_impossible
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial reuse)
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee args)
    (hVoid : ImpureType.ofExpr? d.type = some .void) :
    False := by
  have hComp := st.compiled; rw [hBody] at hComp
  obtain ⟨valCode, _, hValComp, _, _⟩ := compileCode_let_inv hComp
  unfold compileLetValue at hValComp
  obtain ⟨k, hLVK, _⟩ := bind_success hValComp
  unfold Fir.Wasm.letValueKind at hLVK
  rw [hVal] at hLVK
  unfold Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at hLVK
  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type .void hVoid] at hLVK
  simp [Fir.Wasm.impureTypeToAbiKind?, throw, throwThe, MonadExceptOf.throw,
    Bind.bind, Except.bind] at hLVK

/-- **Disjunct 5a** (operand lookup fails: `∀ v, st.sc.arg a ≠ .ok v`) is
unconditionally discharged as `.sourceFault` at `st.n + 1`! -/
theorem argFault_fap_sourceFault
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial reuse)
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {i : Nat} {a : Spec.Arg}
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee args)
    (hArgAt : args[i]? = some a)
    (hNoOk : ∀ v, st.sc.arg a ≠ .ok v) :
    Nonempty (GeneralStepOutcome st) := by
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hArgErr : ∃ e, st.sc.arg a = .error e := by
    cases hA : st.sc.arg a with
    | ok v => exact False.elim (hNoOk v hA)
    | error e => exact ⟨e, rfl⟩
  have hMapErr : ∀ vs, args.mapM st.sc.arg ≠ .ok vs := by
    intro vs hMap
    rw [Array.mapM_eq_mapM_toList] at hMap
    cases hL : args.toList.mapM st.sc.arg with
    | error _ => simp [hL] at hMap
    | ok zs =>
        have hMem : a ∈ args.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hArgAt)
        have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)),
            xs.mapM st.sc.arg = .ok ys → ∀ x ∈ xs, ∃ v, st.sc.arg x = .ok v := by
          intro xs; induction xs with
          | nil => intro _ _ _ h; cases h
          | cons hd tl ih =>
              intro ys hM x hx
              rw [List.mapM_cons] at hM
              obtain ⟨v, hv, hM⟩ := bind_success hM
              obtain ⟨vs', hVs', _⟩ := bind_success hM
              rcases List.mem_cons.mp hx with rfl | hTl
              · exact ⟨v, hv⟩
              · exact ih vs' hVs' x hTl
        obtain ⟨v, hv⟩ := go args.toList zs hL a hMem
        exact hNoOk v hv
  have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
    apply progress_of_runCode_or_fault hSrcAt
    simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
    exact noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_arrayMapM (noFail_scopeArg st.sc) args) fun _ =>
        noFail_pure _
  rcases hProg with ⟨next, hStep⟩ | hFault
  · exfalso
    have hRun : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
        ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) = .ok next := by
      unfold Spec.step Spec.advance at hStep; dsimp only at hStep
      cases hR : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
          ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) with
      | error e => rw [hR] at hStep; cases e <;> simp [Bind.bind, Except.bind] at hStep
      | ok m =>
          rw [hR] at hStep
          simp only [Bind.bind, Except.bind, pure, Except.pure, Sum.inr.injEq] at hStep
          subst m; rfl
    simp only [Spec.runCode, Spec.evalLet, hVal] at hRun
    obtain ⟨_, _, hRun⟩ := bind_success hRun
    obtain ⟨rvs, hRvs, _⟩ := bind_success hRun
    exact hMapErr rvs hRvs
  · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩

/-! ## 3. Polymorphic `.erased`-Returning Call Frame (Push + Return Lemmas) -/

/-- Exact caller frame saved across a call to an `.erased`-returning internal function
(`letTy = .erased`, `calleeTy = .erased`). Unlike `GeneralFrameStackRel.bind` (which
requires `letTy ≠ .erased ∧ letTy ≠ .void`), this frame carries `letTy = .erased` and
`calleeRetKind = .erased` cleanly, and is polymorphic over ANY `CustomFrame` via
`PushesErasedBind`. -/
inductive ErasedBindFrameData
    (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | mk
      {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
      {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
      {callerJoinsCtx : Fir.Wasm.JoinPoints}
      {callerCheckLabels : List Fir.Wasm.LabelTarget} {callerFlow : Flow}
      {callerSc : Spec.Scope .bits32} {y : FVarId} {callerResTy : ImpureType}
      {yIdx : Nat} {restCode : List Instruction}
      {restProg callerOuter : Wasm.Program} {callerLs : Wasm.Locals}
      {callerCurLabels : List StructuredWasmFrame}
      {amSaved am : AddrMap} {callerRetKind ky : AbiKind}
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerResTy ≠ .void → callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerCompiled : compileCode
        { program := mod.program
          localKinds := callerFn.params.toList ++ callerFn.locals.toList
          joins := callerJoinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } tail = .ok restCode)
      (callerEmitted : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
      (callerRestChecked :
        checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
          (some []) restCode = .ok callerFlow)
      (callerYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
      (callerYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
      (callerCompat : AbiKind.erased.leanCompatible ky = true)
      (callerNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
      (callerRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
        v.matchesType callerResTy = true → ValueMatchesKind ky' v)
      (callerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
      (callerKindSound : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
      (callerHygiene : ImpureHygiene.BinderNamesUnique
        (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
          (y :: ImpureHygiene.codeBinders tail)))
      (callerLabelStack : LabelStackRel mod art.symbolic callerFn caches closureCands
        callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
        callerSc.env callerCheckLabels callerFlow)
      (amExt : amSaved.Extends am)
      (tailStack : GeneralFrameStackRel mod art caches closureCands CustomFrame
        sRest wRest amSaved callerRetKind) :
      ErasedBindFrameData mod art caches closureCands CustomFrame
        (.bind callerSc y .erased tail :: sRest)
        (.call 1 [] callerLs (.localSet yIdx :: (restProg ++ callerOuter)) ::
          (callerCurLabels ++ wRest))
        am .erased

/-- Capability witness that an arbitrary `CustomFrame` can push an `ErasedBindFrameData`. -/
def PushesErasedBind
    (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop) :
    Prop :=
  ∀ {sf wf am rk},
    ErasedBindFrameData mod art caches closureCands CustomFrame sf wf am rk →
    CustomFrame sf wf am rk

/-- Real push lemma for `.erased`-returning internal calls (`tDecl = .erased ∧ calleeTy = .erased`),
entering `calleeDecl` in `SimStateRel` and pushing `ErasedBindFrameData` into `CustomFrame`. -/
theorem erasedCall_enter_obligation
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (accepted : WideAccepted mod entry)
    (hCheckedMod : Spec.checkModule .bits32 mod = true)
    (hValid : validateModule art.symbolic = .ok ())
    (hPushErased : PushesErasedBind mod art caches closureCands CustomFrame)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial reuse)
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
    (hCalleeMem : calleeDecl ∈ mod.program.decls)
    (hCalleeVal : calleeDecl.value = .code calleeBody)
    (hEntry : GeneralInternalFuncEntry mod art caches closureCands calleeDecl calleeBody)
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hReg : (mod.metaOf callee).initClass = .regular)
    (hLetEr : ImpureType.ofExpr? d.type = some .erased)
    (hCalleeEr : ImpureType.ofExpr? calleeDecl.type = some .erased)
    (hErArgs : ∀ (i : Nat) p a,
      calleeDecl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → st.sc.arg a = .ok .erased) :
    Nonempty (GeneralStepOutcome st) := by
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hComp := st.compiled; rw [hBody] at hComp
  have hHyg := st.hygiene; rw [hBody] at hHyg
  simp only [ImpureHygiene.codeBinders] at hHyg
  obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
  obtain ⟨tDecl, g', hTyDecl, _, hChkRest⟩ := check_let_tail_dc' hChk0
  have hTEq : tDecl = .erased := Option.some.inj (hTyDecl.symm.trans hLetEr)
  subst tDecl
  have hCalleeName : calleeDecl.name = callee := by
    have hP := Array.find?_some hFind; simpa using hP
  rcases directCall_progress_or_fault hSrcAt hVal hFind hReg hCalleeVal with
    ⟨letTy, rawVals, calleeTy, calleeEnv, hLetTy, hRaw, hCalleeTy, hBind⟩ | ⟨faultN, hFaultDC⟩
  · have hSameLet : letTy = .erased := Option.some.inj (hLetTy.symm.trans hLetEr)
    have hSameCallee : calleeTy = .erased := Option.some.inj (hCalleeTy.symm.trans hCalleeEr)
    subst letTy calleeTy
    have hUniqueCallee := checkedModule_declarationParams_nodup hCheckedMod hFind
    obtain ⟨argCode, restCode, argKinds, restProg, yIdx, calleeLs, callerLsAtCall,
      hArgsComp, hRestComp, hCodeEq, hRestEmit, hYSlot, ⟨hCallerAtCallImg⟩,
      ⟨hCalleeImg⟩, hCalleeEmpty, hCalleeKS, hSrcSteps, hAfterCall⟩ :=
      directCall_enter_general rfl hEntry hVal hEmptyArgs hFind hCalleeName
        hReg hCalleeVal hCalleeEr hLetEr hUniqueCallee hComp st.emitted
        st.image st.emptyStack hRaw
        (accepted_callee_unrefined accepted hSrcAt hVal hFind) hBind hErArgs st.targetAt
    have hCalleeResEq : hEntry.fnSym.results = #[.erased] :=
      (lowerDeclWithClosureCandidates_results_of_type hCalleeVal hCalleeEr hEntry.lowered).2.1 rfl
    have hCalleeRetSound : ∀ ky' v, AbiKind.erased.leanCompatible ky' = true →
        v.matchesType .erased = true → ValueMatchesKind ky' v := by
      intro ky' v hCompat hMatch
      have hKy : ky' = .erased := by
        cases ky' <;> simp [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike] at hCompat
        rfl
      subst ky'
      cases v with
      | erased => exact rfl
      | object ref => cases ref <;> cases hMatch
      | scalar _ => cases hMatch
    have hCalleeFnMem : hEntry.fnSym ∈ art.symbolic.functions := Array.mem_of_getElem? hEntry.symAt
    have hCalleeSig : (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels).callSignature?
        (.declaration callee) = some hEntry.fnSym.signature := by
      rw [← hCalleeName]
      exact fnCheckContextWithLabels_callSignature?_decl hValid
        hEntry.noImport hCalleeFnMem hEntry.nameEq
    have hArgsAllInst := compileDeclarationArguments_all_declArgInst hArgsComp
    have hArgsLen : argCode.length = calleeDecl.params.size := by
      unfold compileDeclarationArguments at hArgsComp
      by_cases hNe : (args.size != calleeDecl.params.size) = true
      · simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hArgsComp
      · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hArgsComp
        have hRawSize : args.size = calleeDecl.params.size := by simpa [bne_iff_ne] using hNe
        have goLen : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction)
            (ak ok : Array AbiKind),
            prs.foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
              let expected ← checkedDeclarationParamKind st.ctx.program calleeDecl pair.fst
              let (argument, actual) ← compileDeclarationArgument st.ctx pair.fst pair.snd
              unless actual.leanCompatible expected do
                throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
              return (acc.1 ++ argument, acc.2.push actual)) (ac, ak) = .ok (oc, ok) →
            oc.length = ac.length + prs.length := by
          intro prs; induction prs with
          | nil => intro ac oc ak ok h; simp [pure, Except.pure] at h; obtain ⟨rfl, _⟩ := h; simp
          | cons pr prs' ih =>
              intro ac oc ak ok h; rw [List.foldlM_cons] at h
              obtain ⟨m, hm, hr⟩ := bind_success h
              obtain ⟨exp', _, hm⟩ := bind_success hm
              obtain ⟨⟨c1, k1⟩, hComp1, hm⟩ := bind_success hm
              by_cases hC' : k1.leanCompatible exp' = true
              · simp only [hC', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm; subst m
                have h1Len : c1.length = 1 := by
                  obtain ⟨_, rfl, _⟩ := compileDeclarationArgument_shape hComp1; rfl
                have hRestL := ih _ _ _ _ hr
                simp [h1Len] at hRestL; simp only [List.length_cons]; omega
              · simp [hC', throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hm
        rw [← Array.foldlM_toList] at hArgsComp
        have hL := goLen (calleeDecl.params.zip args).toList [] argCode #[] argKinds hArgsComp
        simp [Array.toList_zip, hRawSize] at hL; exact hL
    have hPushCall : ∀ (s : OperandStack) (f : Flow),
        checkInstructions (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels)
          (some s) (argCode ++ [.call (.declaration callee)]) = .ok f →
        ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = .erased := by
      intro s f hOk
      rw [checkInstructions_append] at hOk
      obtain ⟨fArgs, hFArgs, hOk⟩ := bind_success hOk
      obtain ⟨fCall, hFCall, hEq⟩ := bind_success hOk
      simp only [pure, Except.pure, Except.ok.injEq] at hEq
      obtain ⟨ks, hLenKs, hFallArgs⟩ := checkInstructions_declArgs_push hArgsAllInst s fArgs hFArgs
      rw [hFallArgs] at hFCall
      have hFall := (checkInstructions_call_exact_result_labels hCalleeSig
        (kRes := .erased) (by simp [Function.signature, hCalleeResEq]) hFCall).1
      have hParamsSz : hEntry.fnSym.signature.params.size = calleeDecl.params.size := by
        have hO := congrArg List.length hEntry.paramOrder
        simp [Function.signature] at hO ⊢; exact hO
      have hTake : (s ++ ks).take ((s ++ ks).length - hEntry.fnSym.signature.params.size) = s := by
        rw [hParamsSz, List.length_append, hLenKs, hArgsLen, Nat.add_sub_cancel, List.take_left]
      rw [hTake] at hFall
      exact ⟨.erased, by rw [← hEq]; exact hFall, rfl⟩
    have hVal0 := st.validated; rw [hCodeEq] at hVal0
    have hValAssoc : checkInstructions
        (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels) (some [])
        ((argCode ++ [.call (.declaration callee)]) ++ [.localSet d.fvarId] ++ restCode) =
        .ok st.curFlow := by
      simpa [List.append_assoc] using hVal0
    obtain ⟨kP, ky, flowRest, hKpEq, hFindY, hCompatY, hValRest, hBrSub⟩ :=
      checkInstructions_let_rest_kind_labels st.nodup hPushCall hValAssoc
    subst kP
    have hTypedCallee := (Spec.checkModule_sound hCheckedMod).typed.declarations calleeDecl hCalleeMem
    obtain ⟨_, gCallee, _, _, hChkCallee⟩ := hTypedCallee
    rw [hCalleeVal] at hChkCallee
    have hCalleeNodup := validateFunction_localsNodup hValid hCalleeFnMem
    have hCalleeHyg : ImpureHygiene.BinderNamesUnique
        (calleeEnv.map Prod.fst ++ [] ++ ImpureHygiene.codeBinders calleeBody) := by
      have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
        (Spec.checkModule_sound hCheckedMod).typed.hygiene calleeDecl hCalleeMem
      have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
      simp only [ImpureHygiene.declBinders, hCalleeVal] at hBNU
      have hSzB := (Spec.RC.bindParams_typed hBind).1
      have hBindEq := hBind
      rw [bind_eq [] hSzB] at hBindEq
      have hEnvMap : ∃ bs, bs.length = calleeDecl.params.size ∧
          calleeEnv = (Spec.RC.pairs calleeDecl.params.toList bs).reverse := by
        have go : ∀ (ps : List Spec.Param) (rvs : List (Spec.Value .bits32))
            (acc : Spec.Env .bits32), ps.length = rvs.length →
            bindList acc ps rvs = .ok calleeEnv →
            ∃ bs, bs.length = ps.length ∧
              calleeEnv = (Spec.RC.pairs ps bs).reverse ++ acc := by
          intro ps; induction ps with
          | nil =>
              intro rvs acc hL hB; cases rvs with
              | cons _ _ => simp at hL
              | nil => simp [bindList] at hB; subst calleeEnv; exact ⟨[], rfl, by simp [Spec.RC.pairs]⟩
          | cons p ps' ih =>
              intro rvs acc hL hB; cases rvs with
              | nil => simp at hL
              | cons rv rvs' =>
                  simp only [bindList] at hB
                  obtain ⟨_, _, hB⟩ := bind_success hB
                  obtain ⟨bv, _, hB⟩ := bind_success hB
                  obtain ⟨bs', hL', hE'⟩ := ih rvs' ((p.fvarId, bv) :: acc) (by simpa using hL) hB
                  exact ⟨bv :: bs', by simp [hL'],
                    by rw [hE']; simp [Spec.RC.pairs, List.reverse_cons, List.append_assoc]⟩
        obtain ⟨bs, hL, hE⟩ := go calleeDecl.params.toList rawVals.toList [] (by simpa using hSzB) hBindEq
        exact ⟨bs, by simpa using hL, by simpa using hE⟩
      obtain ⟨bs, hBsL, hCEEq⟩ := hEnvMap
      rw [hCEEq, List.append_nil]
      simpa [List.append_nil] using
        (binderNamesUnique_jmp_step (jcEnv := []) (jcJoins := []) rfl
          (by rw [Array.length_toList]; exact hBsL)
          (by simpa [ImpureHygiene.paramIds] using hBNU)).2
    obtain ⟨calleeFlow, hCalleeValFlow⟩ := hEntry.validated
    have hStep1 := (hSrcSteps oracle).1
    have hStep2 := (hSrcSteps oracle).2
    have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) =
        .inr ⟨.call callee rawVals, .bind st.sc d.fvarId .erased tail :: st.sFrames, st.rt⟩ := by
      rw [Spec.atTime, hSrcAt]; exact hStep1
    have hAt2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 2) =
        .inr ⟨.code { env := calleeEnv, result := some .erased } calleeBody,
          .bind st.sc d.fvarId .erased tail :: st.sFrames, st.rt⟩ := by
      rw [Spec.atTime, hAt1]; exact hStep2
    have hCustomFrame : CustomFrame
        (.bind st.sc d.fvarId .erased tail :: st.sFrames)
        (.call 1 [] callerLsAtCall (.localSet yIdx :: (restProg ++ st.outer)) ::
          (st.curLabels ++ st.restWasm))
        st.am .erased :=
      hPushErased (.mk st.declMem st.declCode st.lowered st.results (.letTail (hBody ▸ st.bodySub))
        ⟨g', hChkRest⟩ st.declTy st.resEq hRestComp hRestEmit
        hValRest hYSlot hFindY hCompatY st.nodup st.retSound hCallerAtCallImg
        st.kindSound hHyg (st.labelStack.weakenFlow hBrSub) (.refl _) st.stackRel)
    exact ⟨.next
      { n := st.n + 2
        time := st.time + calleeDecl.params.size + 1
        decl := calleeDecl, declBody := calleeBody, fn := hEntry.fnSym
        labels := [], joinsCtx := [], checkLabels := [], curFlow := calleeFlow
        sc := { env := calleeEnv, result := some .erased }, body := calleeBody
        sFrames := .bind st.sc d.fvarId .erased tail :: st.sFrames, rt := st.rt
        am := st.am, store := st.store, ls := calleeLs
        code := hEntry.fnSym.body, prog := hEntry.calleeProg
        outer := functionTerminal art.symbolic hEntry.fnSym
        curLabels := []
        restWasm := .call 1 [] callerLsAtCall (.localSet yIdx :: (restProg ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)
        resTy := .erased, retKind := .erased
        declMem := hCalleeMem, declCode := hCalleeVal
        lowered := hEntry.lowered, results := fun _ =>
          (lowerDeclWithClosureCandidates_results_of_type hCalleeVal hCalleeEr hEntry.lowered).2.1 rfl
        bodySub := .refl calleeBody
        checkCode := ⟨gCallee, hChkCallee⟩
        declTy := hCalleeEr, resEq := rfl, retSound := hCalleeRetSound
        compiled := hEntry.compiled, emitted := hEntry.emitted
        validated := hCalleeValFlow, nodup := hCalleeNodup
        image := hCalleeImg, emptyStack := hCalleeEmpty, kindSound := hCalleeKS
        hygiene := hCalleeHyg, labelStack := .nil
        stackRel := .custom hCustomFrame
        sourceAt := hAt2
        traceRel := st.traceRel, worldEq := st.worldEq, hiddenWorld := st.hiddenWorld
        cachesRel := st.cachesRel, cacheLayout := st.cacheLayout, genuineLift := st.genuineLift
        amExt := st.amExt, heapRel := st.heapRel
        descriptors := st.descriptors, ready := st.ready, idle := st.idle, dispatch := st.dispatch
        chargeKeep := st.chargeKeep, targetAt := hAfterCall }
      (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
  · exact ⟨.sourceFault faultN st.rt.trace hFaultDC rfl⟩

/-- Real return lemma paired with `erasedCall_enter_obligation`: when a callee
with `resTy = .erased` returns `x` holding `.erased` (with no erased-coercion
mismatch) into an `ErasedBindFrameData`, it pops the call frame, binds `y := .erased`
in the caller, and resumes `tail` in `SimStateRel`. -/
theorem erasedBind_return_obligation
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (hCustomMono : ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial reuse)
    {x : FVarId}
    (hBody : st.body = .return x)
    (hResEr : st.resTy = .erased)
    (hFrame : ErasedBindFrameData mod art caches closureCands CustomFrame
      st.sFrames st.restWasm st.am st.retKind)
    (hValErased : ∀ v, st.sc.get x = .ok v → v = .erased) :
    Nonempty (GeneralStepOutcome st) := by
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hComp := st.compiled; rw [hBody] at hComp
  cases hGet : st.sc.get x with
  | error err =>
      have hWrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
        rw [Spec.atTime, hSrcAt]
        unfold Spec.step Spec.advance Spec.runCode
        simp only [hGet, Bind.bind, Except.bind]
        cases err with
        | invalid => rfl
        | failure why =>
            unfold Spec.Scope.get Spec.need at hGet
            cases hLook : st.sc.env.lookup x <;> rw [hLook] at hGet <;> cases hGet
      exact ⟨.sourceFault (st.n + 1) st.rt.trace hWrong rfl⟩
  | ok v =>
      have hvEq : v = .erased := hValErased v hGet
      subst v
      have hChkEr : Spec.checkedValue (a := .bits32) .erased .erased = .ok .erased := rfl
      have hStep1 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.return x), st.sFrames, st.rt⟩ = .inr ⟨.ret .erased, st.sFrames, st.rt⟩ := by
        simp [Spec.step, Spec.advance, Spec.runCode, hGet, st.resEq, hResEr, hChkEr,
          Bind.bind, Except.bind, pure, Except.pure]
      have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inr ⟨.ret .erased, st.sFrames, st.rt⟩ := by
        rw [Spec.atTime, hSrcAt]; exact hStep1
      generalize hSf : st.sFrames = sf at hFrame
      generalize hWf : st.restWasm = wf at hFrame
      generalize hRk : st.retKind = rk at hFrame
      cases hFrame with
      | @mk sRest wRest cDecl cBody tail cFn cLabels cJoinsCtx
          cCheckLabels cFlow cSc y cResTy yIdx restCode restProg cOuter cLs
          cCurLabels amSaved _ cRetKind ky hCMem hCCode hCLowered hCResults hCTailSub
          hCChk hCDty hCResEq hCComp hCEmit hCRestChk hYSlot hFindY hCompatY
          hCNodup hCRetSound hCImg hCKS hCHyg hCLblStack hAmExt hTailStack =>
      rw [hSf] at hAt1
      have hStep2 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.ret .erased, .bind cSc y .erased tail :: sRest, st.rt⟩ =
          .inr ⟨.code (Spec.boundScope cSc y .erased) tail, sRest, st.rt⟩ := by
        simp [Spec.step, Spec.advance, Spec.continueLet, hChkEr,
          Spec.boundScope, Bind.bind, Except.bind, pure, Except.pure]
      have hAt2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inr ⟨.code (Spec.boundScope cSc y .erased) tail, sRest, st.rt⟩ := by
        rw [Spec.atTime, hAt1]; exact hStep2
      have hRetComp : st.code = [.localGet x, .ret] := return_compiled hComp
      have hRetEmit : instructions art.symbolic st.fn st.labels [.localGet x, .ret] = .ok st.prog := by
        simpa [hRetComp] using st.emitted
      obtain ⟨c, hLocC, hValRel⟩ := st.image.reads trivial hGet
      obtain ⟨retIdx, hRetSlot, hRetPhys⟩ := st.image.physical hLocC
      have hProgEq : st.prog = [.localGet retIdx, .ret] := return_adapted hRetEmit hRetSlot
      have hTargetAt : atTime (returnMachine (readInstance art init) (services.trap tgt)
          art.adapted.wasmModule hosts.env) initial st.time =
          .inr ⟨st.store, .running st.ls (.localGet retIdx :: .ret :: st.outer),
            st.curLabels ++ (.call 1 [] cLs (.localSet yIdx :: (restProg ++ cOuter)) ::
              (cCurLabels ++ wRest))⟩ := by
        have hT := st.targetAt
        rw [hProgEq, hWf] at hT
        simpa only [List.cons_append, List.nil_append] using hT
      obtain ⟨cOut, ⟨hCImg'⟩, hCEmpty, hAfterRet⟩ :=
        directCall_return_frame (cache := readInstance art init) (trap := services.trap tgt)
          (wm := art.adapted.wasmModule) (env := hosts.env) (initial := initial)
          (time := st.time) (store := st.store) (calleeLs := st.ls) (callerLs := cLs)
          (retIdx := retIdx) (yIdx := yIdx) (c := c) (v := .erased) (amSaved := amSaved)
          (am := st.am) (callerSc := cSc) (y := y) (callerFn := cFn)
          (calleeOuter := st.outer) (callerRest := restProg ++ cOuter)
          (calleeLabels := st.curLabels) (restFrames := cCurLabels ++ wRest)
          st.labelStack.allLabels hTargetAt hRetPhys st.emptyStack hAmExt hValRel hYSlot hCImg
      obtain ⟨hFreshY, hNextHyg⟩ := binderNamesUnique_let_step hCHyg
      have hEnvExtY : EnvExtends cSc.env (Spec.boundScope cSc y .erased).env :=
        EnvExtends.cons_fresh fun p hp => hFreshY p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hValKy : ∀ k', findLocalKind? (cFn.params.toList ++ cFn.locals.toList) y = some k' →
          ValueMatchesKind k' .erased := by
        intro k' hk'
        rw [hFindY] at hk'; cases hk'
        exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp rfl
      exact ⟨.next
        { n := st.n + 2
          time := st.time + st.curLabels.length + 4
          decl := cDecl, declBody := cBody, fn := cFn
          labels := cLabels, joinsCtx := cJoinsCtx, checkLabels := cCheckLabels, curFlow := cFlow
          sc := Spec.boundScope cSc y .erased, body := tail
          sFrames := sRest, rt := st.rt
          am := st.am, store := st.store, ls := cOut
          code := restCode, prog := restProg, outer := cOuter
          curLabels := cCurLabels, restWasm := wRest
          resTy := cResTy, retKind := cRetKind
          declMem := hCMem, declCode := hCCode, lowered := hCLowered, results := hCResults
          bodySub := hCTailSub
          checkCode := hCChk, declTy := hCDty, resEq := hCResEq, retSound := hCRetSound
          compiled := hCComp, emitted := hCEmit, validated := hCRestChk, nodup := hCNodup
          image := hCImg', emptyStack := hCEmpty
          kindSound := KindSound.bind hCKS hValKy
          hygiene := by simpa [Spec.boundScope] using hNextHyg
          labelStack := hCLblStack.extendEnv hEnvExtY
          stackRel := hTailStack.mono hCustomMono hAmExt
          sourceAt := hAt2
          traceRel := st.traceRel, worldEq := st.worldEq, hiddenWorld := st.hiddenWorld
          cachesRel := st.cachesRel, cacheLayout := st.cacheLayout, genuineLift := st.genuineLift
          amExt := st.amExt, heapRel := st.heapRel
          descriptors := st.descriptors, ready := st.ready, idle := st.idle, dispatch := st.dispatch
          chargeKeep := st.chargeKeep, targetAt := hAfterRet }
        (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩

/-! ## 4. Main Obligation Theorem: Discharging `OpenStepObligations.internalCallFallback` -/

/-- Check that `st.validated` forces `tDecl = .erased ↔ calleeTy = .erased` whenever the
caller's local slot for `d.fvarId` preserves erasedness (`tDecl = .erased ↔ ky = .erased`,
which holds for every declaration lowered by `lowerDeclWithClosureCandidates`). -/
private theorem erased_type_iff_of_entry
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (hValid : validateModule art.symbolic = .ok ())
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial reuse)
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
    {tDecl calleeTy : ImpureType}
    (hCalleeVal : calleeDecl.value = .code calleeBody)
    (hEntry : GeneralInternalFuncEntry mod art caches closureCands calleeDecl calleeBody)
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (_hTyDecl : ImpureType.ofExpr? d.type = some tDecl)
    (hCalleeTy : ImpureType.ofExpr? calleeDecl.type = some calleeTy)
    (hCalleeNotVoid : calleeTy ≠ .void)
    (hCallerLetErasedAlign : ∀ ky,
      findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some ky →
      (tDecl = .erased ↔ ky = .erased)) :
    tDecl = .erased ↔ calleeTy = .erased := by
  have hCalleeName : calleeDecl.name = callee := by
    have hP := Array.find?_some hFind; simpa using hP
  have hCalleeFnMem : hEntry.fnSym ∈ art.symbolic.functions := Array.mem_of_getElem? hEntry.symAt
  have hCalleeSig : (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels).callSignature?
      (.declaration callee) = some hEntry.fnSym.signature := by
    rw [← hCalleeName]
    exact fnCheckContextWithLabels_callSignature?_decl hValid
      hEntry.noImport hCalleeFnMem hEntry.nameEq
  have hComp := st.compiled; rw [hBody] at hComp
  obtain ⟨valCode, restCode, hValComp, _, hCodeEq⟩ := compileCode_let_inv hComp
  unfold compileLetValue at hValComp
  obtain ⟨_, _, hValComp⟩ := bind_success hValComp
  rw [hVal] at hValComp; dsimp only at hValComp
  simp only [hFind, hEmptyArgs, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hValComp
  obtain ⟨⟨argCode, argKinds⟩, hArgsComp, hValEq⟩ := bind_success hValComp
  simp only [pure, Except.pure, Except.ok.injEq] at hValEq
  have hArgsAll := compileDeclarationArguments_all_declArgInst hArgsComp
  have hParamsSz : hEntry.fnSym.signature.params.size = calleeDecl.params.size := by
    have hO := congrArg List.length hEntry.paramOrder
    simp [Function.signature] at hO ⊢; exact hO
  have hArgsLen : argCode.length = calleeDecl.params.size := by
    unfold compileDeclarationArguments at hArgsComp
    by_cases hNe : (args.size != calleeDecl.params.size) = true
    · simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hArgsComp
    · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hArgsComp
      have hRawSize : args.size = calleeDecl.params.size := by simpa [bne_iff_ne] using hNe
      have goLen : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction)
          (ak ok : Array AbiKind),
          prs.foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
            let expected ← checkedDeclarationParamKind mod.program calleeDecl pair.fst
            let (argument, actual) ← compileDeclarationArgument st.ctx pair.fst pair.snd
            unless actual.leanCompatible expected do
              throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
            return (acc.1 ++ argument, acc.2.push actual)) (ac, ak) = .ok (oc, ok) →
          oc.length = ac.length + prs.length := by
        intro prs; induction prs with
        | nil => intro ac oc ak ok h; simp [pure, Except.pure] at h; obtain ⟨rfl, _⟩ := h; simp
        | cons pr prs' ih =>
            intro ac oc ak ok h; rw [List.foldlM_cons] at h
            obtain ⟨m, hm, hr⟩ := bind_success h
            obtain ⟨exp', _, hm⟩ := bind_success hm
            obtain ⟨⟨c1, k1⟩, hComp1, hm⟩ := bind_success hm
            by_cases hC' : k1.leanCompatible exp' = true
            · simp only [hC', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm; subst m
              have h1Len : c1.length = 1 := by
                obtain ⟨_, rfl, _⟩ := compileDeclarationArgument_shape hComp1; rfl
              have hRestL := ih _ _ _ _ hr
              simp [h1Len] at hRestL; simp only [List.length_cons]; omega
            · simp [hC', throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hm
      rw [← Array.foldlM_toList] at hArgsComp
      have hL := goLen (calleeDecl.params.zip args).toList [] argCode #[] argKinds hArgsComp
      simp [Array.toList_zip, hRawSize] at hL; exact hL
  -- Recover the single result kind `calleeRetKind` of `hEntry.fnSym`.
  have hResSz : hEntry.fnSym.results.size = 1 :=
    (lowerDeclWithClosureCandidates_results_of_type hCalleeVal hCalleeTy hEntry.lowered).2.2 hCalleeNotVoid
  obtain ⟨calleeRetKind, hResEq⟩ : ∃ k, hEntry.fnSym.results = #[k] := by
    cases hR : hEntry.fnSym.results.toList with
    | nil =>
        have : hEntry.fnSym.results.size = 0 := by rw [← Array.length_toList, hR]; rfl
        omega
    | cons k rest =>
        cases rest with
        | nil => exact ⟨k, Array.toList_inj.mp (by simpa using hR)⟩
        | cons _ _ =>
            have : hEntry.fnSym.results.size ≥ 2 := by rw [← Array.length_toList, hR]; simp
            omega
  have hPushCall : ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels)
        (some s) (argCode ++ [.call (.declaration callee)]) = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = calleeRetKind := by
    intro s f hOk
    rw [checkInstructions_append] at hOk
    obtain ⟨fArgs, hFArgs, hOk⟩ := bind_success hOk
    obtain ⟨fCall, hFCall, hEq⟩ := bind_success hOk
    simp only [pure, Except.pure, Except.ok.injEq] at hEq
    obtain ⟨ks, hLenKs, hFallArgs⟩ := checkInstructions_declArgs_push hArgsAll s fArgs hFArgs
    rw [hFallArgs] at hFCall
    have hFall := (checkInstructions_call_exact_result_labels hCalleeSig
      (kRes := calleeRetKind) (by simp [Function.signature, hResEq]) hFCall).1
    have hTake : (s ++ ks).take ((s ++ ks).length - hEntry.fnSym.signature.params.size) = s := by
      rw [hParamsSz, List.length_append, hLenKs, hArgsLen, Nat.add_sub_cancel, List.take_left]
    rw [hTake] at hFall
    exact ⟨calleeRetKind, by rw [← hEq]; exact hFall, rfl⟩
  have hVal0 := st.validated
  rw [hCodeEq, ← hValEq] at hVal0
  have hValAssoc : checkInstructions
      (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels) (some [])
      ((argCode ++ [.call (.declaration callee)]) ++ [.localSet d.fvarId] ++ restCode) =
      .ok st.curFlow := by
    simpa [List.append_assoc] using hVal0
  obtain ⟨kP, ky, _, hKpEq, hFindY, hCompatY, _, _⟩ :=
    checkInstructions_let_rest_kind_labels st.nodup hPushCall hValAssoc
  subst kP
  have hRetErIff : calleeTy = .erased ↔ calleeRetKind = .erased := by
    constructor
    · intro hEr
      have h1 := (lowerDeclWithClosureCandidates_results_of_type hCalleeVal hCalleeTy hEntry.lowered).2.1 hEr
      rw [hResEq] at h1
      simpa using h1
    · intro hK
      subst hK
      by_contra hNe
      obtain ⟨k', hRes', _⟩ :=
        lowerDeclWithClosureCandidates_resultKind_sound hCalleeVal hCalleeTy ⟨hNe, hCalleeNotVoid⟩ hEntry.lowered
      have hEqK : k' = .erased := by
        rw [hResEq] at hRes'; simpa using hRes'.symm
      subst hEqK
      -- `calleeTy` is neither `.erased` nor `.void`, yet `hRes'` says `fnSym.results = #[.erased]`: impossible!
      have hAbiEq : Fir.Wasm.abiKind? calleeDecl.type = .ok (Fir.Wasm.impureTypeToAbiKind? calleeTy) :=
        Fir.Wasm.abiKind?_eq_impureType_ofExpr? calleeDecl.type calleeTy hCalleeTy
      have hLow := hEntry.lowered
      unfold lowerDeclWithClosureCandidates at hLow
      simp only [hCalleeVal] at hLow
      obtain ⟨_, _, hLow⟩ := bind_success hLow
      obtain ⟨_, _, hLow⟩ := bind_success hLow
      obtain ⟨_, _, hLow⟩ := bind_success hLow
      obtain ⟨_, _, hLow⟩ := bind_success hLow
      cases hEff : effectiveDeclarationResultKind? calleeDecl with
      | some ek =>
          simp only [hEff, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
            Option.some.injEq] at hLow
          have hEk : ek = .erased := by
            have hR := congrArg Fir.Wasm.Function.results hLow
            rw [hResEq] at hR; simpa using hR
          subst ek
          unfold effectiveDeclarationResultKind? at hEff
          cases hCT : calleeTy with
          | erased => exact hNe hCT
          | void => exact hCalleeNotVoid hCT
          | object | tagged =>
              rw [hCT] at hAbiEq
              simp [hAbiEq, Fir.Wasm.impureTypeToAbiKind?, pure, Bind.bind, Option.bind] at hEff
          | scalar s =>
              rw [hCT] at hAbiEq
              cases s <;> simp [hAbiEq, Fir.Wasm.impureTypeToAbiKind?, pure, Bind.bind, Option.bind] at hEff
          | tobject =>
              rw [hCT] at hAbiEq
              simp only [hAbiEq, Fir.Wasm.impureTypeToAbiKind?, hCalleeVal,
                Bind.bind, Option.bind, pure, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEff
              cases hDP : declaredParameterKinds? calleeDecl with
              | none => simp [hDP] at hEff
              | some dp =>
                  simp only [hDP] at hEff
                  cases hSL : straightLineResultKind? dp calleeBody with
                  | none => simp [hSL] at hEff
                  | some sl =>
                      simp only [hSL] at hEff
                      split at hEff
                      · rename_i hRef
                        simp only [Option.some.injEq] at hEff
                        subst sl
                        simp [AbiKind.refines] at hRef
                      · simp at hEff
      | none =>
          simp only [hEff] at hLow
          cases hRK : resultKinds calleeDecl.type with
          | error _ => simp [hRK, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hLow
          | ok resArr =>
              simp only [hRK, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
                Option.some.injEq] at hLow
              have hResArrEq : resArr = #[.erased] := by
                have hR := congrArg Fir.Wasm.Function.results hLow
                rw [hResEq] at hR; exact hR
              subst resArr
              unfold resultKinds at hRK
              cases hCT : calleeTy with
              | erased => exact hNe hCT
              | void => exact hCalleeNotVoid hCT
              | object | tagged | tobject =>
                  rw [hCT] at hAbiEq
                  simp only [hAbiEq, Fir.Wasm.impureTypeToAbiKind?, pure, Except.pure,
                    Bind.bind, Except.bind, Except.ok.injEq] at hRK
                  have h0 := congrArg (fun a => a[0]?) hRK
                  simp at h0
              | scalar s =>
                  rw [hCT] at hAbiEq
                  cases s <;> (
                    simp only [hAbiEq, Fir.Wasm.impureTypeToAbiKind?, pure, Except.pure,
                      Bind.bind, Except.bind, Except.ok.injEq] at hRK
                    have h0 := congrArg (fun a => a[0]?) hRK
                    simp at h0)
  have hCompatErIff : calleeRetKind = .erased ↔ ky = .erased := by
    cases calleeRetKind <;> cases ky <;>
      simp [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike] at hCompatY ⊢
  exact (hCallerLetErasedAlign ky hFindY).trans (hCompatErIff.symm.trans hRetErIff.symm)

/-- Discharge a non-direct internal call when its result or destination is erased,
or when the callee cannot be called directly. The caller alignment fact follows
from the state's own lowering witness; erased arguments are supplied by the
accepted producer path. -/
theorem internalCallFallback_obligation
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (accepted : WideAccepted mod entry)
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (hPushErased : PushesErasedBind mod art
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names =>
        mod.program.decls.filter fun target => names.contains target.name)
      CustomFrame)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names =>
        mod.program.decls.filter fun target => names.contains target.name)
      CustomFrame budgetGuard input init am0 initial reuse)
    (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
    (calleeDecl : Spec.Decl) (calleeBody : Spec.Code)
    (hMem : calleeDecl ∈ mod.program.decls) (hCode : calleeDecl.value = .code calleeBody)
    (hBody : st.body = .let d tail) (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hCallerLetErasedAlign : ∀ tDecl ky,
      ImpureType.ofExpr? d.type = some tDecl →
      findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some ky →
      (tDecl = .erased ↔ ky = .erased))
    (hErArgs : ∀ (i : Nat) (p : Spec.Param) (a : Spec.Arg),
      calleeDecl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → st.sc.arg a = .ok .erased)
    (hFall : internalFuncOfLower hChecked hLower hValid calleeDecl calleeBody hMem hCode = none ∨
      (mod.metaOf callee).initClass ≠ .regular ∨
      (∃ t, ImpureType.ofExpr? d.type = some t ∧ (t = .erased ∨ t = .void)) ∨
      (∃ t, ImpureType.ofExpr? calleeDecl.type = some t ∧ (t = .erased ∨ t = .void))) :
    Nonempty (GeneralStepOutcome st) := by
  -- 1. If `initClass ≠ .regular`, immediately `.sourceFault`!
  by_cases hReg : (mod.metaOf callee).initClass = .regular
  · -- 2. Check `d.type` and `calleeDecl.type` (exist by `Spec.Check` on `st.checkCode` and `hChecked`).
    obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
    obtain ⟨tDecl, _, hTyDecl, _, _⟩ := check_let_tail_dc' hChk0
    have hTypedCallee := (Spec.checkModule_sound hChecked).typed.declarations calleeDecl hMem
    obtain ⟨calleeTy, _, hCalleeTy, _, _⟩ := hTypedCallee
    -- 3. Rule out `tDecl = .void` (Disjunct 3a) and `calleeTy = .void` (Disjunct 4a & Disjunct 1!).
    by_cases hLetVoid : tDecl = .void
    · exact False.elim (voidLet_fap_impossible st hBody hVal (hLetVoid ▸ hTyDecl))
    · by_cases hCalleeVoid : calleeTy = .void
      · exact False.elim (voidCallee_impossible_at_let hChecked hLower hValid st hBody hVal
          hEmptyArgs hFind hCode (hCalleeVoid ▸ hCalleeTy))
      · -- 4. Now `internalFuncOfLower` ALWAYS yields `some hEntry`!
        obtain ⟨hEntry⟩ :=
          internalFuncEntry_of_lower hChecked hLower hValid hMem hCode hCalleeTy hCalleeVoid
        have hIff := erased_type_iff_of_entry hValid st hCode hEntry hBody hVal hEmptyArgs
          hFind hTyDecl hCalleeTy hCalleeVoid (fun ky hKy => hCallerLetErasedAlign tDecl ky hTyDecl hKy)
        have hBothEr : tDecl = .erased ∧ calleeTy = .erased := by
          rcases hFall with hNone | hNR | ⟨t, ht, hEv⟩ | ⟨t, ht, hEv⟩
          · exfalso
            have hNotNone : internalFuncOfLower hChecked hLower hValid
                calleeDecl calleeBody hMem hCode ≠ none := by
              unfold internalFuncOfLower
              split
              · rename_i hTy
                rw [hTy] at hCalleeTy
                cases hCalleeTy
              · rename_i ty hTy
                have hTyEq : ty = calleeTy := Option.some.inj (hTy.symm.trans hCalleeTy)
                subst ty
                split
                · simp
                · rename_i hVoid
                  exact False.elim (hCalleeVoid (by simpa using hVoid))
            exact hNotNone hNone
          · exact False.elim (hNR hReg)
          · have hEq : t = tDecl := Option.some.inj (ht.symm.trans hTyDecl)
            subst t
            rcases hEv with hE | hV
            · exact ⟨hE, hIff.mp hE⟩
            · exact False.elim (hLetVoid hV)
          · have hEq : t = calleeTy := Option.some.inj (ht.symm.trans hCalleeTy)
            subst t
            rcases hEv with hE | hV
            · exact ⟨hIff.mpr hE, hE⟩
            · exact False.elim (hCalleeVoid hV)
        exact erasedCall_enter_obligation accepted hChecked hValid hPushErased st hMem hCode hEntry
          hBody hVal hEmptyArgs hFind hReg (hBothEr.1 ▸ hTyDecl) (hBothEr.2 ▸ hCalleeTy) hErArgs
  · exact nonRegular_fap_sourceFault st hBody hVal hEmptyArgs hFind hReg

end FirTalos.HostedSteps
