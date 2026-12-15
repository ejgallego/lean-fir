import FirTalos.ConcreteReuseCapacityCacheCorrectness
import FirTalos.Adapter
import Batteries.Tactic.OpenPrivate

open private declarationParamStep
  declarationParamFold_exact
  exceptArrayForM_ok_of_mem
  exceptListMapM_getElem?_eq_some
  exceptListFilterMapM_source_of_mem
  declaration_eq_of_namesUnique
  externalImport_declaration?
  declarationName_of_findDecl?
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/--
Recover the concrete Wasm non-import bound, target function row, parameter
count, and singleton result count for the declaration selected by a saturated
closure call resolution from real Talos adaptation plus the minimal generated
symbolic-module row facts:
- `noImport`: the target declaration name is not shadowed by the import prefix;
- `rowShape`: any lowered symbolic function row carrying `r.function` has
  `r.parameterKinds.size` parameters and a single result.

No explicit numeric lookup assumptions are used; the concrete index and target
function come directly from `FirTalos.callIndex?` and `FirTalos.adapt`.
-/
theorem saturatedClosure_targetFunction_of_adapt
    {ctx : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite ctx decl sourceEnv}
    {sm : Fir.Wasm.Module}
    {target : AdaptedModule}
    {ix : Nat}
    (r : SaturatedClosureCallResolution ctx sourceRuntime site)
    (adapted : FirTalos.adapt sm = .ok target)
    (callFound : FirTalos.callIndex? sm (.declaration r.function) = some ix)
    (noImport : FirTalos.findImportTarget? sm (.declaration r.function) = none)
    (rowShape : ∀ sf ∈ sm.functions, sf.name = r.function →
      sf.params.size = r.parameterKinds.size ∧ sf.results.size = 1) :
    target.wasmModule.imports.length ≤ ix ∧
      ∃ fn : Wasm.Function,
        target.wasmModule.funcs[ix - target.wasmModule.imports.length]? = some fn ∧
        fn.numParams = r.parameterKinds.size ∧
        fn.results.length = 1 := by
  have functionTarget : FirTalos.findFunctionTarget? sm r.function = some ix := by
    change (FirTalos.findImportTarget? sm (.declaration r.function) <|>
      FirTalos.findFunctionTarget? sm r.function) = some ix at callFound
    rw [noImport] at callFound
    exact callFound
  unfold FirTalos.findFunctionTarget? at functionTarget
  cases idxEq : sm.functions.findIdx? (·.name == r.function) with
  | none =>
      simp [idxEq] at functionTarget
  | some idx =>
      simp only [idxEq, Option.map_some, Option.some.injEq] at functionTarget
      obtain ⟨inBounds, matchesName, _⟩ :=
        Array.findIdx?_eq_some_iff_getElem.mp idxEq
      let sf := sm.functions[idx]
      have sfMem : sf ∈ sm.functions := Array.getElem_mem inBounds
      have sfName : sf.name = r.function := beq_iff_eq.mp matchesName
      have sfFoundList : sm.functions.toList[idx]? = some sf := by
        simp [sf]
      have ⟨hParams, hResults⟩ := rowShape sf sfMem sfName
      obtain ⟨functions, functionsAdapted, targetLayout⟩ :=
        FirTalos.Correctness.adapt_preserves_module_layout adapted
      have importCount : target.wasmModule.imports.length = sm.imports.size :=
        FirTalos.Correctness.adapt_preserves_import_count adapted
      obtain ⟨fn, fnAdapted, fnFoundList⟩ :=
        exceptListMapM_getElem?_eq_some functionsAdapted sfFoundList
      have signature := FirTalos.Correctness.function_preserves_signature fnAdapted
      refine ⟨by rw [importCount, ← functionTarget]; omega, fn, ?_, ?_, ?_⟩
      · rw [importCount, ← functionTarget, targetLayout]
        simpa using fnFoundList
      · simp [Wasm.Function.numParams, signature.1, hParams]
      · simp [signature.2.2, hResults]

private theorem lowerWithClosureTargetFilter_parts
    {program : Fir.LeanIR.ImpureProgram}
    {closureTargets? : Option (Array Name)}
    {sm : Fir.Wasm.Module}
    (lowered : Fir.Wasm.lowerWithClosureTargetFilter program closureTargets? = .ok sm) :
    program.decls.filterMapM
        (Fir.Wasm.lowerDeclWithClosureCandidates program
          (Fir.Wasm.cachedDeclarationNames program)
          (closureTargets?.map fun names =>
            program.decls.filter fun target => names.contains target.name)) =
      .ok sm.functions ∧
    ∃ externalImports,
      sm.imports =
          (Fir.Wasm.collectRuntimeOps sm.functions).mapIdx
              Fir.Wasm.runtimeImport ++ externalImports ∧
        (program.decls.filterMapM (fun declaration =>
            match declaration.value with
            | .extern _ => do
                match Fir.Wasm.externalImport declaration with
                | .ok import_ => return some import_
                | .error error => throw (Fir.Wasm.CompileError.abi error)
            | .code _ => pure none) :
          Except Fir.Wasm.CompileError (Array Fir.Wasm.Import)) =
            .ok externalImports := by
  unfold Fir.Wasm.lowerWithClosureTargetFilter at lowered
  dsimp only [Bind.bind, Except.bind] at lowered
  cases functionsEq :
      program.decls.filterMapM
          (Fir.Wasm.lowerDeclWithClosureCandidates program
            (Fir.Wasm.cachedDeclarationNames program)
            (closureTargets?.map fun names =>
              program.decls.filter fun target => names.contains target.name)) with
  | error error =>
      rw [functionsEq] at lowered
      contradiction
  | ok functions =>
      rw [functionsEq] at lowered
      dsimp only at lowered
      by_cases operations :
          (Fir.Wasm.collectRuntimeOps functions).all
              Fir.Wasm.RuntimeOp.abiWellFormed = true
      · simp only [operations, ↓reduceIte] at lowered
        split at lowered
        · contradiction
        · rename_i externalImports externalEq
          simp only [pure, Except.pure, Except.ok.injEq] at lowered
          subst sm
          exact ⟨rfl, externalImports, rfl, externalEq⟩
      · simp only [operations, throw, throwThe, MonadExceptOf.throw] at lowered
        contradiction

private theorem findImportTarget?_eq_none_of_lowerWithClosureTargetFilter
    {program : Fir.LeanIR.ImpureProgram}
    {closureTargets? : Option (Array Name)}
    {sm : Fir.Wasm.Module}
    {declarationName : Name}
    {declaration : LCNF.Decl .impure}
    {sourceCode : LCNF.Code .impure}
    (namesUnique : program.NamesUnique)
    (lowered : Fir.Wasm.lowerWithClosureTargetFilter program closureTargets? = .ok sm)
    (declarationFound : program.findDecl? declarationName = some declaration)
    (bodyEq : declaration.value = .code sourceCode) :
    FirTalos.findImportTarget? sm (.declaration declarationName) = none := by
  obtain ⟨_, externalImports, importsEq, externalMappedArray⟩ :=
    lowerWithClosureTargetFilter_parts lowered
  have externalMappedList :
      (program.decls.toList.filterMapM (fun sourceDeclaration =>
            match sourceDeclaration.value with
            | .extern _ => do
                match Fir.Wasm.externalImport sourceDeclaration with
                | .ok import_ => return some import_
                | .error error => throw (Fir.Wasm.CompileError.abi error)
            | .code _ => pure none) :
        Except Fir.Wasm.CompileError (List Fir.Wasm.Import)) =
          .ok externalImports.toList := by
    rw [← Array.toList_filterMapM, externalMappedArray]
    rfl
  have declarationMember : declaration ∈ program.decls.toList := by
    obtain ⟨_, index, inBounds, selected, _⟩ :=
      Array.find?_eq_some_iff_getElem.mp declarationFound
    have member : declaration ∈ program.decls := by
      rw [← selected]
      exact Array.getElem_mem inBounds
    simpa using member
  have declarationNameEq : declaration.name = declarationName :=
    declarationName_of_findDecl? declarationFound
  cases importFound : FirTalos.findImportTarget? sm (.declaration declarationName) with
  | none => rfl
  | some importIndex =>
      exfalso
      obtain ⟨importInBounds, importMatches, _⟩ :=
        Array.findIdx?_eq_some_iff_getElem.mp importFound
      let import_ := sm.imports[importIndex]
      have importName : import_.declaration? = some declarationName :=
        beq_iff_eq.mp importMatches
      have importMember : import_ ∈ sm.imports := Array.getElem_mem importInBounds
      rw [importsEq] at importMember
      rcases Array.mem_append.mp importMember with runtimeMember | externalMember
      · obtain ⟨operationIndex, operationInBounds, runtimeEq⟩ :=
          Array.exists_of_mem_mapIdx runtimeMember
        have noDeclaration : import_.declaration? = none := by
          rw [← runtimeEq]
          rfl
        rw [noDeclaration] at importName
        contradiction
      · have externalMemberList : import_ ∈ externalImports.toList := by
          simpa using externalMember
        obtain ⟨externalDeclaration, externalDeclarationMember, selected⟩ :=
          exceptListFilterMapM_source_of_mem externalMappedList externalMemberList
        cases externalValue : externalDeclaration.value with
        | code externalCode =>
            simp [externalValue, pure, Except.pure] at selected
        | extern metadata =>
            cases importedEq : Fir.Wasm.externalImport externalDeclaration with
            | error error =>
                simp [externalValue, importedEq] at selected
            | ok externalImport =>
                simp only [externalValue, importedEq, pure, Except.pure,
                  Except.ok.injEq, Option.some.injEq] at selected
                subst externalImport
                have externalImportName := externalImport_declaration? importedEq
                have externalNameEq : externalDeclaration.name = declarationName := by
                  rw [externalImportName] at importName
                  exact Option.some.inj importName
                have declarationsEq : externalDeclaration = declaration :=
                  declaration_eq_of_namesUnique namesUnique
                    externalDeclarationMember declarationMember
                    (externalNameEq.trans declarationNameEq.symm)
                subst externalDeclaration
                rw [bodyEq] at externalValue
                contradiction

private theorem lowerDeclWithClosureCandidates_name
    {program : Fir.LeanIR.ImpureProgram}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    {declaration : LCNF.Decl .impure}
    {sf : Fir.Wasm.Function}
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? declaration = .ok (some sf)) :
    sf.name = declaration.name := by
  unfold Fir.Wasm.lowerDeclWithClosureCandidates at lowered
  cases valueEq : declaration.value with
  | extern _ =>
      simp [valueEq, pure, Except.pure] at lowered
  | code code =>
      simp only [valueEq, Bind.bind, Except.bind] at lowered
      cases paramsEq : Fir.Wasm.addDeclarationParams program declaration with
      | error _ => simp [paramsEq] at lowered
      | ok paramLocals =>
          simp only [paramsEq] at lowered
          cases localsEq : Fir.Wasm.collectLocals [] code with
          | error _ => simp [localsEq] at lowered
          | ok rawLocals =>
              simp only [localsEq] at lowered
              cases refinedEq :
                  Fir.Wasm.refineNamedCallLocalKinds program rawLocals code with
              | error _ => simp [refinedEq] at lowered
              | ok bodyLocals =>
                  simp only [refinedEq] at lowered
                  cases bodyEq :
                      Fir.Wasm.compileCode {
                        program := program
                        localKinds := paramLocals.reverse ++ bodyLocals.reverse
                        cachedDeclarations := cachedDeclarations
                        closureCandidates? := closureCandidates? } code with
                  | error _ => simp [bodyEq] at lowered
                  | ok body =>
                      simp only [bodyEq] at lowered
                      cases effEq : Fir.Wasm.effectiveDeclarationResultKind? declaration with
                      | some kind =>
                          simp only [effEq, pure, Except.pure,
                            Except.ok.injEq, Option.some.injEq] at lowered
                          rw [← lowered]
                      | none =>
                          simp only [effEq] at lowered
                          cases resEq : Fir.Wasm.resultKinds declaration.type with
                          | error _ => simp [resEq] at lowered
                          | ok results =>
                              simp only [resEq, pure, Except.pure,
                                Except.ok.injEq, Option.some.injEq] at lowered
                              rw [← lowered]

private theorem lowerDeclWithClosureCandidates_rowShape
    {program : Fir.LeanIR.ImpureProgram}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    {declaration : LCNF.Decl .impure}
    {sf : Fir.Wasm.Function}
    {parameterKinds : Array AbiKind}
    {resultKind : AbiKind}
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? declaration = .ok (some sf))
    (paramUnique : Fir.Wasm.declarationParameterIdsUnique declaration = true)
    (parametersKnown :
      Fir.Wasm.declarationParameterKinds? program declaration = some parameterKinds)
    (targetResult :
      Fir.Wasm.effectiveDeclarationResultKind? declaration = some resultKind) :
    sf.params.size = parameterKinds.size ∧ sf.results.size = 1 := by
  unfold Fir.Wasm.lowerDeclWithClosureCandidates at lowered
  cases valueEq : declaration.value with
  | extern _ =>
      simp [valueEq, pure, Except.pure] at lowered
  | code code =>
      simp only [valueEq, Bind.bind, Except.bind] at lowered
      cases paramsEq : Fir.Wasm.addDeclarationParams program declaration with
      | error _ => simp [paramsEq] at lowered
      | ok paramLocals =>
          simp only [paramsEq] at lowered
          cases localsEq : Fir.Wasm.collectLocals [] code with
          | error _ => simp [localsEq] at lowered
          | ok rawLocals =>
              simp only [localsEq] at lowered
              cases refinedEq :
                  Fir.Wasm.refineNamedCallLocalKinds program rawLocals code with
              | error _ => simp [refinedEq] at lowered
              | ok bodyLocals =>
                  simp only [refinedEq] at lowered
                  cases bodyEq :
                      Fir.Wasm.compileCode {
                        program := program
                        localKinds := paramLocals.reverse ++ bodyLocals.reverse
                        cachedDeclarations := cachedDeclarations
                        closureCandidates? := closureCandidates? } code with
                  | error _ => simp [bodyEq] at lowered
                  | ok body =>
                      simp only [bodyEq, targetResult, pure, Except.pure,
                        Except.ok.injEq, Option.some.injEq] at lowered
                      have namesNodup := declarationParameterNamesNodup paramUnique
                      unfold Fir.Wasm.declarationParameterKinds? at parametersKnown
                      rw [Array.mapM_eq_mapM_toList] at parametersKnown
                      cases listKnown :
                          declaration.params.toList.mapM
                            (Fir.Wasm.declarationParamKind? program declaration) with
                      | none => simp [listKnown] at parametersKnown
                      | some listKinds =>
                          have kindsEq : parameterKinds = listKinds.toArray := by
                            simpa [listKnown] using parametersKnown.symm
                          have folded := declarationParamFold_exact
                            (program := program) (declaration := declaration)
                            (params := declaration.params.toList) (kinds := listKinds)
                            (locals := []) namesNodup (by simp) listKnown
                          unfold Fir.Wasm.addDeclarationParams at paramsEq
                          change declaration.params.foldlM
                              (declarationParamStep program declaration) [] =
                            .ok paramLocals at paramsEq
                          rw [← Array.foldlM_toList, folded] at paramsEq
                          have localsEq' :
                              paramLocals =
                                ((declaration.params.toList.zip listKinds).map
                                  (fun pair => (pair.fst.fvarId, pair.snd))).reverse := by
                            simpa using (Except.ok.inj paramsEq).symm
                          have lenKinds : listKinds.length = declaration.params.toList.length := by
                            have go : ∀ (ps : List (LCNF.Param .impure)) (ks : List AbiKind),
                                ps.mapM (Fir.Wasm.declarationParamKind? program declaration) =
                                  some ks → ks.length = ps.length := by
                              intro ps
                              induction ps with
                              | nil =>
                                  intro ks h
                                  simp only [List.mapM_nil, pure,
                                    Option.some.injEq] at h
                                  subst ks
                                  rfl
                              | cons p rest ih =>
                                  intro ks h
                                  cases hp : Fir.Wasm.declarationParamKind? program declaration p with
                                  | none => simp [List.mapM_cons, hp] at h
                                  | some k =>
                                      cases hr : rest.mapM
                                          (Fir.Wasm.declarationParamKind? program declaration) with
                                      | none => simp [List.mapM_cons, hp, hr] at h
                                      | some ks' =>
                                          simp only [List.mapM_cons, hp, hr, Bind.bind,
                                            Option.bind_some, pure,
                                            Option.some.injEq] at h
                                          subst ks
                                          simp [ih ks' hr]
                            exact go declaration.params.toList listKinds listKnown
                          subst sf
                          subst parameterKinds
                          simp [localsEq', lenKinds]

private theorem declarationParameterIdsUnique_of_validateSupported
    {program : Fir.LeanIR.ImpureProgram}
    {declarationName : Name}
    {declaration : LCNF.Decl .impure}
    (validated : Fir.Wasm.validateSupported program = .ok ())
    (declarationFound : program.findDecl? declarationName = some declaration) :
    Fir.Wasm.declarationParameterIdsUnique declaration = true := by
  have declarationMember : declaration ∈ program.decls := by
    obtain ⟨_, index, inBounds, selected, _⟩ :=
      Array.find?_eq_some_iff_getElem.mp declarationFound
    rw [← selected]
    exact Array.getElem_mem inBounds
  have declarationValidated :
      Fir.Wasm.validateSupportedDecl program declaration = .ok () := by
    unfold Fir.Wasm.validateSupported at validated
    exact exceptArrayForM_ok_of_mem validated declarationMember
  have supported : Fir.Wasm.supportedDecl program declaration = true := by
    by_contra notSupported
    have supportedFalse : Fir.Wasm.supportedDecl program declaration = false :=
      Bool.eq_false_iff.mpr notSupported
    cases valueEq : declaration.value <;>
      simp [Fir.Wasm.validateSupportedDecl, valueEq, supportedFalse]
        at declarationValidated
  unfold Fir.Wasm.supportedDecl at supported
  simp only [Bool.and_eq_true] at supported
  exact supported.2.1.1

/--
Discharge both generated-source row facts directly from real production lowering
`Fir.Wasm.lowerWithClosureTargetFilter` (covering both generic `lower` and
filtered `lowerWithClosureTargets`), top-level declaration-name uniqueness, and
single-scope parameter-identifier uniqueness of `r.target`.
-/
theorem saturatedClosure_targetFunction_of_lowerWithClosureTargetFilter
    {ctx : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite ctx decl sourceEnv}
    {closureTargets? : Option (Array Name)}
    {sm : Fir.Wasm.Module}
    {target : AdaptedModule}
    {ix : Nat}
    (r : SaturatedClosureCallResolution ctx sourceRuntime site)
    (namesUnique : ctx.program.NamesUnique)
    (paramUnique : Fir.Wasm.declarationParameterIdsUnique r.target = true)
    (lowered : Fir.Wasm.lowerWithClosureTargetFilter ctx.program closureTargets? = .ok sm)
    (adapted : FirTalos.adapt sm = .ok target)
    (callFound : FirTalos.callIndex? sm (.declaration r.function) = some ix) :
    target.wasmModule.imports.length ≤ ix ∧
      ∃ fn : Wasm.Function,
        target.wasmModule.funcs[ix - target.wasmModule.imports.length]? = some fn ∧
        fn.numParams = r.parameterKinds.size ∧
        fn.results.length = 1 := by
  have noImport : FirTalos.findImportTarget? sm (.declaration r.function) = none :=
    findImportTarget?_eq_none_of_lowerWithClosureTargetFilter
      namesUnique lowered r.targetFound r.bodyEq
  obtain ⟨functionsEq, _⟩ := lowerWithClosureTargetFilter_parts lowered
  have functionsList :
      ctx.program.decls.toList.filterMapM
          (Fir.Wasm.lowerDeclWithClosureCandidates ctx.program
            (Fir.Wasm.cachedDeclarationNames ctx.program)
            (closureTargets?.map fun names =>
              ctx.program.decls.filter fun target => names.contains target.name)) =
        .ok sm.functions.toList := by
    rw [← Array.toList_filterMapM, functionsEq]
    rfl
  have targetMember : r.target ∈ ctx.program.decls.toList := by
    obtain ⟨_, index, inBounds, selected, _⟩ :=
      Array.find?_eq_some_iff_getElem.mp r.targetFound
    have member : r.target ∈ ctx.program.decls := by
      rw [← selected]
      exact Array.getElem_mem inBounds
    simpa using member
  have rowShape : ∀ sf ∈ sm.functions, sf.name = r.function →
      sf.params.size = r.parameterKinds.size ∧ sf.results.size = 1 := by
    intro sf sfMem sfName
    have sfListMem : sf ∈ sm.functions.toList := by simpa using sfMem
    obtain ⟨sourceDecl, sourceDeclMem, loweredDecl⟩ :=
      exceptListFilterMapM_source_of_mem functionsList sfListMem
    have sourceDeclName : sourceDecl.name = r.function :=
      (lowerDeclWithClosureCandidates_name loweredDecl).symm.trans sfName
    have declEq : sourceDecl = r.target :=
      declaration_eq_of_namesUnique namesUnique sourceDeclMem targetMember
        (sourceDeclName.trans r.targetName.symm)
    subst declEq
    exact lowerDeclWithClosureCandidates_rowShape loweredDecl
      paramUnique r.parametersKnown r.targetResult
  exact saturatedClosure_targetFunction_of_adapt r adapted callFound noImport rowShape

/--
Corollary for ordinary supported lowering `Fir.Wasm.lowerSupported`, requiring
no extra generated-source row facts beyond `NamesUnique`, `lowerSupported`,
`adapt`, and `callIndex?`.
-/
theorem saturatedClosure_targetFunction_of_lowerSupported
    {ctx : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite ctx decl sourceEnv}
    {sm : Fir.Wasm.Module}
    {target : AdaptedModule}
    {ix : Nat}
    (r : SaturatedClosureCallResolution ctx sourceRuntime site)
    (namesUnique : ctx.program.NamesUnique)
    (lowered : Fir.Wasm.lowerSupported ctx.program = .ok sm)
    (adapted : FirTalos.adapt sm = .ok target)
    (callFound : FirTalos.callIndex? sm (.declaration r.function) = some ix) :
    target.wasmModule.imports.length ≤ ix ∧
      ∃ fn : Wasm.Function,
        target.wasmModule.funcs[ix - target.wasmModule.imports.length]? = some fn ∧
        fn.numParams = r.parameterKinds.size ∧
        fn.results.length = 1 := by
  have ⟨validated, loweredRaw⟩ :
      Fir.Wasm.validateSupported ctx.program = .ok () ∧
        Fir.Wasm.lowerWithClosureTargetFilter ctx.program none = .ok sm := by
    unfold Fir.Wasm.lowerSupported at lowered
    cases validationEq : Fir.Wasm.validateSupported ctx.program with
    | error _ =>
        simp only [validationEq, Bind.bind, Except.bind] at lowered
        contradiction
    | ok validatedUnit =>
        have unitEq : validatedUnit = () := Subsingleton.elim _ _
        subst validatedUnit
        simp only [validationEq, pure, Except.pure] at lowered
        cases rawEq : Fir.Wasm.lower ctx.program with
        | error _ =>
            simp only [rawEq] at lowered
            contradiction
        | ok mod =>
            simp only [rawEq, Except.ok.injEq] at lowered
            subst mod
            exact ⟨rfl, rawEq⟩
  exact saturatedClosure_targetFunction_of_lowerWithClosureTargetFilter r
    namesUnique
    (declarationParameterIdsUnique_of_validateSupported validated r.targetFound)
    loweredRaw adapted callFound

/--
Corollary for closed-package filtered supported lowering
`Fir.Wasm.lowerSupportedWithClosureTargets`, requiring no extra generated-source
row facts beyond `NamesUnique`, `lowerSupportedWithClosureTargets`, `adapt`,
and `callIndex?`.
-/
theorem saturatedClosure_targetFunction_of_lowerSupportedWithClosureTargets
    {ctx : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite ctx decl sourceEnv}
    {closureTargets : Array Name}
    {sm : Fir.Wasm.Module}
    {target : AdaptedModule}
    {ix : Nat}
    (r : SaturatedClosureCallResolution ctx sourceRuntime site)
    (namesUnique : ctx.program.NamesUnique)
    (lowered : Fir.Wasm.lowerSupportedWithClosureTargets ctx.program closureTargets = .ok sm)
    (adapted : FirTalos.adapt sm = .ok target)
    (callFound : FirTalos.callIndex? sm (.declaration r.function) = some ix) :
    target.wasmModule.imports.length ≤ ix ∧
      ∃ fn : Wasm.Function,
        target.wasmModule.funcs[ix - target.wasmModule.imports.length]? = some fn ∧
        fn.numParams = r.parameterKinds.size ∧
        fn.results.length = 1 := by
  have ⟨validated, loweredRaw⟩ :
      Fir.Wasm.validateSupported ctx.program = .ok () ∧
        Fir.Wasm.lowerWithClosureTargetFilter ctx.program (some closureTargets) = .ok sm := by
    unfold Fir.Wasm.lowerSupportedWithClosureTargets at lowered
    cases validationEq : Fir.Wasm.validateSupported ctx.program with
    | error _ =>
        simp only [validationEq, Bind.bind, Except.bind] at lowered
        contradiction
    | ok validatedUnit =>
        have unitEq : validatedUnit = () := Subsingleton.elim _ _
        subst validatedUnit
        simp only [validationEq, pure, Except.pure] at lowered
        cases rawEq : Fir.Wasm.lowerWithClosureTargets ctx.program closureTargets with
        | error _ =>
            simp only [rawEq] at lowered
            contradiction
        | ok mod =>
            simp only [rawEq, Except.ok.injEq] at lowered
            subst mod
            exact ⟨rfl, rawEq⟩
  exact saturatedClosure_targetFunction_of_lowerWithClosureTargetFilter r
    namesUnique
    (declarationParameterIdsUnique_of_validateSupported validated r.targetFound)
    loweredRaw adapted callFound

/--
Direct `ConcreteSupportedFunction` entry point: recovers the concrete non-import
bound, target `Wasm.Function`, parameter count, and singleton result count for
`r` with zero extra hypotheses beyond `spec`, `r`, and `callIndex?`.
-/
theorem saturatedClosure_targetFunction_of_supportedFunction
    {program : Fir.LeanIR.ImpureProgram}
    {ctx : Fir.Wasm.Context}
    {functionCode : LCNF.Code .impure}
    {sm : Fir.Wasm.Module}
    {callerFn : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite ctx decl sourceEnv}
    {ix : Nat}
    (spec : ConcreteSupportedFunction program ctx functionCode sm callerFn target hosts)
    (r : SaturatedClosureCallResolution ctx sourceRuntime site)
    (callFound : FirTalos.callIndex? sm (.declaration r.function) = some ix) :
    target.wasmModule.imports.length ≤ ix ∧
      ∃ fn : Wasm.Function,
        target.wasmModule.funcs[ix - target.wasmModule.imports.length]? = some fn ∧
        fn.numParams = r.parameterKinds.size ∧
        fn.results.length = 1 := by
  have namesUnique : ctx.program.NamesUnique := by
    rw [spec.contextProgram]
    exact spec.programNamesUnique
  have lowered : Fir.Wasm.lowerSupported ctx.program = .ok sm := by
    rw [spec.contextProgram]
    exact spec.lowered
  exact saturatedClosure_targetFunction_of_lowerSupported
    r namesUnique lowered spec.adapted callFound

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
