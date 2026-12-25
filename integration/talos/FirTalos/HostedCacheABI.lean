import Batteries.Tactic.OpenPrivate
import FirTalos.HostedBackend
import Fir.Compiler.CacheArity

/-!
# Result kinds of initializer rows

Follow signatures backwards through cached-export routing, tail-call
elimination and lowering, including both defined and imported functions.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit.CachedExport

open private hostedCompile_lower_and_route lower_success_has_code_row
  findDecl_of_nameUnique_mem checkedParamRows addDeclarationParams_checkedRows
  from FirTalos.HostedBackend
open private filterMapM_source_of_mem lower_functions_of_success from FirTalos.HostedBackend
open private declaredParameterKinds? straightLineResultKind? from Fir.Wasm.Lower
open private routeOne singletonResult? from Fir.Wasm.Emit.CachedExport

private def lowerExternalImport (decl : LCNF.Decl .impure) : Except CompileError (Option Fir.Wasm.Import) :=
  match decl.value with
  | .extern _ =>
      match Fir.Wasm.externalImport decl with
      | .ok import_ => .ok (some import_)
      | .error error => .error (.abi error)
  | .code _ => .ok none

private theorem bind_ok {ε α β : Type} {left : Except ε α} {next : α → Except ε β}
    {result : β} (ok : Except.bind left next = .ok result) :
    ∃ value, left = .ok value ∧ next value = .ok result := by
  cases left with
  | error error => simp [Except.bind] at ok
  | ok value => exact ⟨value, rfl, by simpa [Except.bind] using ok⟩

private theorem except_map_ok {ε α β : Type} {f : α → β}
    {input : Except ε α} {output : β}
    (ok : (Except.ok output : Except ε β) = input.map f) :
    ∃ value, input = .ok value ∧ f value = output := by
  cases input with
  | error error => simp [Except.map] at ok
  | ok value =>
      simp only [Except.map, Except.ok.injEq] at ok
      exact ⟨value, rfl, ok.symm⟩

private theorem listMapM_length {α β ε : Type} {emit : α → Except ε β} :
    ∀ {items : List α} {results : List β}, items.mapM emit = .ok results →
      results.length = items.length := by
  intro items
  induction items with
  | nil =>
      intro results done
      have resultEq : results = [] := by
        simpa only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] using done.symm
      subst results
      rfl
  | cons head tail ih =>
      intro results done
      simp only [List.mapM_cons, Bind.bind, Except.bind] at done
      cases headOk : emit head with
      | error error => simp [headOk] at done
      | ok value =>
          cases tailOk : tail.mapM emit with
          | error error => simp [headOk, tailOk] at done
          | ok rest =>
              have resultEq : results = value :: rest := by
                simpa [headOk, tailOk, pure, Except.pure] using done.symm
              subst results
              have length := ih tailOk
              simp [length]

private theorem listFoldM_externalParam_size :
    ∀ (items : List Lean.Expr) (initial result : Array Fir.Wasm.AbiKind),
      items.foldlM (fun params type => do
        match ← Fir.Wasm.abiKind? type with
        | some kind => return params.push kind
        | none => return params.push .erased) initial = .ok result →
      result.size = initial.size + items.length := by
  intro items
  induction items with
  | nil =>
      intro initial result done
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at done
      cases done
      simp
  | cons type tail ih =>
      intro initial result done
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at done
      cases classified : Fir.Wasm.abiKind? type with
      | error error => simp [classified] at done
      | ok kind? =>
          cases kind? with
          | none =>
              have tailDone : tail.foldlM (fun params type => do
                  match ← Fir.Wasm.abiKind? type with
                  | some kind => return params.push kind
                  | none => return params.push .erased)
                  (initial.push .erased) = .ok result := by
                simpa [classified, pure, Except.pure, Bind.bind, Except.bind] using done
              have size := ih (initial.push .erased) result tailDone
              rw [size]
              simp
              omega
          | some kind =>
              have tailDone : tail.foldlM (fun params type => do
                  match ← Fir.Wasm.abiKind? type with
                  | some kind => return params.push kind
                  | none => return params.push .erased)
                  (initial.push kind) = .ok result := by
                simpa [classified, pure, Except.pure, Bind.bind, Except.bind] using done
              have size := ih (initial.push kind) result tailDone
              rw [size]
              simp
              omega

private theorem externalImport_params_size
    {declaration : LCNF.Decl .impure} {imported : Fir.Wasm.Import}
    (external : Fir.Wasm.externalImport declaration = .ok imported) :
    imported.signature.params.size = declaration.params.size := by
  unfold Fir.Wasm.externalImport at external
  cases signature : Fir.Wasm.ExternalTypes.signature {
      params := declaration.params.map (·.type), result := declaration.type } with
  | error error =>
      simp only [signature] at external
      cases external
  | ok signatureValue =>
      simp only [signature, pure, Except.pure] at external
      cases external
      unfold Fir.Wasm.ExternalTypes.signature at signature
      simp only [Bind.bind, Except.bind] at signature
      obtain ⟨paramKinds, paramsOk, resultOk⟩ := bind_ok signature
      have paramsSize : paramKinds.size = declaration.params.size := by
        rw [← Array.foldlM_toList] at paramsOk
        change ((declaration.params.map (·.type)).toList.foldlM (fun params type => do
          match ← Fir.Wasm.abiKind? type with
          | some kind => return params.push kind
          | none => return params.push .erased) #[] = .ok paramKinds) at paramsOk
        have size := listFoldM_externalParam_size
          (declaration.params.map (·.type)).toList #[] paramKinds paramsOk
        simpa using size
      cases resultKinds : Fir.Wasm.resultKinds declaration.type with
      | error error => simp [resultKinds] at resultOk
      | ok results =>
          simp only [resultKinds, pure, Except.pure, Except.ok.injEq] at resultOk
          cases resultOk
          simpa using paramsSize

private theorem lower_success_externalImports
    {program : ImpureProgram} {module : Fir.Wasm.Module}
    (success : Fir.Wasm.lower program = .ok module) :
    ∃ imports : Array Fir.Wasm.Import,
      program.decls.filterMapM lowerExternalImport =
        (Except.ok imports : Except CompileError (Array Fir.Wasm.Import)) ∧
      module.imports = (Fir.Wasm.collectRuntimeOps module.functions).mapIdx Fir.Wasm.runtimeImport ++ imports := by
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter at success
  simp only [Option.map, Bind.bind, Except.bind] at success
  obtain ⟨functions, functionsOk, restOk⟩ := bind_ok success
  cases operationsOk : (Fir.Wasm.collectRuntimeOps functions).all Fir.Wasm.RuntimeOp.abiWellFormed with
  | false => simp [operationsOk] at restOk
  | true =>
      simp only [operationsOk, ↓reduceIte] at restOk
      obtain ⟨imports, importsOk, outputOk⟩ := bind_ok restOk
      simp only [pure, Except.pure, Except.ok.injEq] at outputOk
      cases outputOk
      refine ⟨imports, ?_, rfl⟩
      change Array.filterMapM
        (fun decl => (match decl.value with
          | .extern _ => match Fir.Wasm.externalImport decl with
            | .ok import_ => .ok (some import_)
            | .error error => .error (.abi error)
          | .code _ => .ok none : Except CompileError (Option Fir.Wasm.Import)))
        program.decls = (Except.ok imports : Except CompileError (Array Fir.Wasm.Import))
      exact importsOk

private theorem effective_ne_none_of_abiKind_some
    {declaration : LCNF.Decl .impure} {kind : Fir.Wasm.AbiKind}
    (classified : Fir.Wasm.abiKind? declaration.type = .ok (some kind)) :
    Fir.Wasm.effectiveDeclarationResultKind? declaration ≠ none := by
  intro empty
  by_cases tagged : kind = .tobject
  · subst kind
    cases value : declaration.value with
    | extern metadata =>
        simp [Fir.Wasm.effectiveDeclarationResultKind?, classified, value] at empty
    | code code =>
        cases params : declaredParameterKinds? declaration with
        | none => simp [Fir.Wasm.effectiveDeclarationResultKind?, classified, value, params] at empty
        | some locals =>
            cases stepResult : straightLineResultKind? locals code with
            | none =>
                simp [Fir.Wasm.effectiveDeclarationResultKind?, classified, value, params, stepResult] at empty
            | some actualKind =>
                cases refines : actualKind.refines .tobject with
                | false =>
                    simp [Fir.Wasm.effectiveDeclarationResultKind?, classified, value, params, stepResult,
                      refines] at empty
                | true =>
                    simp [Fir.Wasm.effectiveDeclarationResultKind?, classified, value, params, stepResult,
                      refines] at empty
  · cases value : declaration.value with
    | extern metadata =>
        simp [Fir.Wasm.effectiveDeclarationResultKind?, classified, value] at empty
    | code code =>
        simp [Fir.Wasm.effectiveDeclarationResultKind?, classified, value, tagged] at empty

private theorem abiKind_of_resultKinds_first
    {type : Lean.Expr} {results : Array Fir.Wasm.AbiKind} {kind : Fir.Wasm.AbiKind}
    (selected : Fir.Wasm.resultKinds type = .ok results)
    (first : results[0]? = some kind) :
    Fir.Wasm.abiKind? type = .ok (some kind) := by
  unfold Fir.Wasm.resultKinds at selected
  cases classified : Fir.Wasm.abiKind? type with
  | error error =>
      simp only [classified, Bind.bind, Except.bind] at selected
      cases selected
  | ok kind? =>
      cases kind? with
      | none =>
          have resultsEmpty : results = #[] := by
            simpa [classified, Bind.bind, Except.bind, pure, Except.pure] using selected
          subst results
          simp at first
      | some actual =>
          have resultsEq : results = #[actual] := by
            simpa [classified, Bind.bind, Except.bind, pure, Except.pure] using selected.symm
          subst results
          have actualEq : actual = kind := by simpa using first
          subst actual
          rfl

private theorem codeResultKind_of_loweredSignature
    {program : ImpureProgram} {cached : Array Name}
    {declaration : LCNF.Decl .impure} {code : LCNF.Code .impure}
    {function : Fir.Wasm.Function} {kind : Fir.Wasm.AbiKind}
    (isCode : declaration.value = .code code)
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cached none declaration =
      .ok (some function))
    (lane : function.results[0]? = some kind) :
    Fir.Wasm.effectiveDeclarationResultKind? declaration = some kind := by
  obtain ⟨params, results, _paramsOk, resultSelected, _name, _functionParams,
      functionResults⟩ := Fir.Compiler.Coverage.lowerDecl_code_success_signature isCode lowered
  have laneResults : results[0]? = some kind := by rw [← functionResults]; exact lane
  cases effective : Fir.Wasm.effectiveDeclarationResultKind? declaration with
  | some actual =>
      rw [effective] at resultSelected
      rw [resultSelected] at laneResults
      have actualEq : actual = kind := by simpa using laneResults
      simp [actualEq]
  | none =>
      rw [effective] at resultSelected
      have abi := abiKind_of_resultKinds_first resultSelected laneResults
      exact False.elim (effective_ne_none_of_abiKind_some abi effective)

private theorem externalImport_resultKinds
    {declaration : LCNF.Decl .impure} {imported : Fir.Wasm.Import}
    (external : Fir.Wasm.externalImport declaration = .ok imported) :
    Fir.Wasm.resultKinds declaration.type = .ok imported.signature.results := by
  unfold Fir.Wasm.externalImport at external
  cases signature : Fir.Wasm.ExternalTypes.signature {
      params := declaration.params.map (·.type), result := declaration.type } with
  | error error =>
      simp only [signature] at external
      cases external
  | ok signatureValue =>
      simp only [signature, pure, Except.pure] at external
      cases external
      unfold Fir.Wasm.ExternalTypes.signature at signature
      simp only [Bind.bind, Except.bind] at signature
      obtain ⟨paramKinds, paramsOk, resultOk⟩ := bind_ok signature
      cases resultKinds : Fir.Wasm.resultKinds declaration.type with
      | error error => simp [resultKinds] at resultOk
      | ok results =>
          simp only [resultKinds, pure, Except.pure, Except.ok.injEq] at resultOk
          cases resultOk
          rfl

private theorem externalEffectiveResultKind
    {declaration : LCNF.Decl .impure} {metadata : ExternAttrData}
    {kind : Fir.Wasm.AbiKind}
    (external : declaration.value = .extern metadata)
    (classified : Fir.Wasm.abiKind? declaration.type = .ok (some kind)) :
    Fir.Wasm.effectiveDeclarationResultKind? declaration = some kind := by
  by_cases tagged : kind = .tobject
  · subst kind
    simp [Fir.Wasm.effectiveDeclarationResultKind?, classified, external]
  · simp [Fir.Wasm.effectiveDeclarationResultKind?, classified, external]

private theorem externalResultKind_of_importSignature
    {declaration : LCNF.Decl .impure} {metadata : ExternAttrData}
    {imported : Fir.Wasm.Import} {kind : Fir.Wasm.AbiKind}
    (external : declaration.value = .extern metadata)
    (importedOk : Fir.Wasm.externalImport declaration = .ok imported)
    (lane : imported.signature.results[0]? = some kind) :
    Fir.Wasm.effectiveDeclarationResultKind? declaration = some kind := by
  have resultKinds := externalImport_resultKinds importedOk
  have classified := abiKind_of_resultKinds_first resultKinds lane
  exact externalEffectiveResultKind external classified

private theorem sourceDeclaration_of_callSignatureResult
    {program : ImpureProgram} {source : Fir.Wasm.Module}
    {name : Name} {kind : Fir.Wasm.AbiKind}
    (lowered : Fir.Wasm.lower program = .ok source)
    (namesUnique : program.NamesUnique)
    (paramsUnique : ∀ declaration ∈ program.decls,
      (declaration.params.toList.map (fun parameter => parameter.fvarId.name)).Nodup)
    (typeOf : ∀ declaration ∈ program.decls,
      ∃ ty, ImpureType.ofExpr? declaration.type = some ty)
    (signatureParamsEmpty : ∀ signature,
      source.callSignature? (.declaration name) = some signature → signature.params.isEmpty)
    (selected : (source.callSignature? (.declaration name)).bind
      (·.results[0]?) = some kind) :
    ∃ declaration ty,
      program.findDecl? name = some declaration ∧
      ImpureType.ofExpr? declaration.type = some ty ∧
      Fir.Wasm.effectiveDeclarationResultKind? declaration = some kind ∧
      declaration.params.isEmpty := by
  cases importFound : source.imports.find? (·.declaration? == some name) with
  | some imported =>
      have lane : imported.signature.results[0]? = some kind := by
        simpa [Fir.Wasm.Module.callSignature?, importFound] using selected
      have importedSignature : source.callSignature? (.declaration name) =
          some imported.signature := by simp [Fir.Wasm.Module.callSignature?, importFound]
      have importedParamsEmpty : imported.signature.params.isEmpty :=
        signatureParamsEmpty imported.signature importedSignature
      have importedName : imported.declaration? = some name :=
        beq_iff_eq.mp (Array.find?_eq_some_iff_getElem.mp importFound).1
      have importedMember : imported ∈ source.imports :=
        Array.mem_of_find?_eq_some importFound
      obtain ⟨externalImports, externalMapped, importTableEq⟩ :=
        lower_success_externalImports lowered
      have externalMappedList :
          program.decls.toList.filterMapM lowerExternalImport = .ok externalImports.toList := by
        rw [← Array.toList_filterMapM, externalMapped]
        rfl
      rw [importTableEq] at importedMember
      rcases Array.mem_append.mp importedMember with runtimeMember | externalMember
      · obtain ⟨index, _indexBound, runtimeEq⟩ := Array.mem_iff_getElem.mp runtimeMember
        rw [Array.getElem_mapIdx] at runtimeEq
        rw [← runtimeEq] at importedName
        simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?] at importedName
      · have externalMemberList : imported ∈ externalImports.toList := by simpa using externalMember
        obtain ⟨declaration, declarationMember, selectedExternal⟩ :=
          filterMapM_source_of_mem externalMappedList externalMemberList
        cases value : declaration.value with
        | code code =>
            simp [lowerExternalImport, value] at selectedExternal
        | extern metadata =>
            have externalImport : Fir.Wasm.externalImport declaration = .ok imported := by
              simp only [value, lowerExternalImport] at selectedExternal
              cases result : Fir.Wasm.externalImport declaration with
              | error error => simp [result] at selectedExternal
              | ok emitted => simpa [result] using selectedExternal
            have declarationName : declaration.name = name := by
              have keyEq := (Fir.Wasm.externalImport_names externalImport).1
              have nameEq : some declaration.name = some name := by
                simpa [Fir.Wasm.Import.declaration?, keyEq] using importedName
              exact Option.some.inj nameEq
            have declarationParamsEmpty : declaration.params.isEmpty := by
              have importedSize : imported.signature.params.size = 0 := by
                simpa [Array.isEmpty] using importedParamsEmpty
              have paramsSize := externalImport_params_size externalImport
              have declarationSize : declaration.params.size = 0 := by omega
              simpa [Array.isEmpty] using declarationSize
            obtain ⟨ty, typeEq⟩ := typeOf declaration (Array.mem_toList_iff.mp declarationMember)
            refine ⟨declaration, ty, ?_, typeEq,
              externalResultKind_of_importSignature value externalImport lane, declarationParamsEmpty⟩
            exact findDecl_of_nameUnique_mem namesUnique
              (Array.mem_toList_iff.mp declarationMember) declarationName
  | none =>
      cases functionFound : source.functions.find? (·.name == name) with
      | none => simp [Fir.Wasm.Module.callSignature?, importFound, functionFound] at selected
      | some function =>
          have lane : function.results[0]? = some kind := by
            simpa [Fir.Wasm.Module.callSignature?, importFound, functionFound,
              Fir.Wasm.Function.signature] using selected
          have functionSignature : source.callSignature? (.declaration name) =
              some function.signature := by
            simp [Fir.Wasm.Module.callSignature?, importFound, functionFound]
          have functionParamsEmpty : function.params.isEmpty := by
            have signatureEmpty := signatureParamsEmpty function.signature functionSignature
            simpa [Fir.Wasm.Function.signature, Array.isEmpty] using signatureEmpty
          have functionMember : function ∈ source.functions := Array.mem_of_find?_eq_some functionFound
          have functionRows := lower_functions_of_success lowered
          have functionRowsList :
              program.decls.toList.filterMapM
                (Fir.Wasm.lowerDecl program (Fir.Wasm.cachedDeclarationNames program)) =
                .ok source.functions.toList := by
            rw [← Array.toList_filterMapM, functionRows]
            rfl
          obtain ⟨declaration, declarationMember, selectedDeclaration⟩ :=
            filterMapM_source_of_mem functionRowsList
              (Array.mem_toList_iff.mpr functionMember)
          cases value : declaration.value with
          | extern metadata =>
              simp [Fir.Wasm.lowerDecl, Fir.Wasm.lowerDeclWithClosureCandidates,
                value, pure, Except.pure] at selectedDeclaration
          | code code =>
              have codeLowered :
                  Fir.Wasm.lowerDeclWithClosureCandidates program
                    (Fir.Wasm.cachedDeclarationNames program) none declaration =
                    .ok (some function) := by
                simpa [Fir.Wasm.lowerDecl] using selectedDeclaration
              obtain ⟨parameterLocals, _results, paramsOk, _resultSelected,
                  emittedName, functionParams, _functionResults⟩ :=
                Fir.Compiler.Coverage.lowerDecl_code_success_signature value codeLowered
              have functionName : function.name = name :=
                beq_iff_eq.mp (Array.find?_eq_some_iff_getElem.mp functionFound).1
              have declarationName : declaration.name = name := emittedName.symm.trans functionName
              obtain ⟨ty, typeEq⟩ := typeOf declaration (Array.mem_toList_iff.mp declarationMember)
              have parameterNamesUnique := paramsUnique declaration
                (Array.mem_toList_iff.mp declarationMember)
              have declarationParamsEmpty : declaration.params.isEmpty := by
                have functionSize : function.params.size = 0 := by
                  simpa [Array.isEmpty] using functionParamsEmpty
                have localSize : parameterLocals.length = 0 := by
                  rw [functionParams] at functionSize
                  simpa using functionSize
                have rowsEquation := addDeclarationParams_checkedRows
                  (program := program) parameterNamesUnique
                rw [paramsOk] at rowsEquation
                obtain ⟨checkedRows, rows, rowListEq⟩ := except_map_ok rowsEquation
                have checkedRowsEmpty : checkedRows.length = 0 := by
                  have reverseEmpty : checkedRows.reverse.length = 0 := by
                    rw [rowListEq]
                    exact localSize
                  simpa using reverseEmpty
                have mappedRows : declaration.params.toList.mapM
                    (fun parameter => do
                      let kind ← Fir.Wasm.checkedDeclarationParamKind program declaration parameter
                      pure (parameter.fvarId, kind)) = .ok checkedRows := by
                  simpa [checkedParamRows] using rows
                have mappedLength := listMapM_length mappedRows
                have declarationLength : declaration.params.toList.length = 0 := by
                  omega
                have declarationSize : declaration.params.size = 0 := by
                  simpa using declarationLength
                simpa [Array.isEmpty] using declarationSize
              refine ⟨declaration, ty, ?_, typeEq,
                codeResultKind_of_loweredSignature value codeLowered lane, declarationParamsEmpty⟩
              exact findDecl_of_nameUnique_mem namesUnique
                (Array.mem_toList_iff.mp declarationMember) declarationName

private theorem routeOne_preserves_imports
    (module : Fir.Wasm.Module) (name : Name) (out : Fir.Wasm.Module)
    (routed : routeOne module name = .ok out) :
    out.imports = module.imports := by
  cases slotFound : module.initializers.findIdx? (· == name) with
  | none =>
      simp [routeOne, slotFound] at routed
      injection routed with outEq
      subst out
      rfl
  | some slot =>
      cases functionFound : module.functions.findIdx? (·.name == name) with
      | none =>
          simp [routeOne, slotFound, functionFound] at routed
          injection routed with outEq
          subst out
          rfl
      | some index =>
          cases resultKind : singletonResult? module.functions[index]!.results with
          | none => simp [routeOne, slotFound, functionFound, resultKind] at routed
          | some kind =>
              cases operation : module.runtimeOperations.contains (.cacheSet name kind) with
              | false =>
                  have operationAbsent : ¬ RuntimeOp.cacheSet name kind ∈ module.runtimeOperations := by
                    intro present
                    have contains : module.runtimeOperations.contains (.cacheSet name kind) = true :=
                      Array.contains_eq_true_of_mem present
                    rw [operation] at contains
                    contradiction
                  simp [routeOne, slotFound, functionFound, resultKind, operationAbsent] at routed
                  exfalso
                  cases routed
              | true =>
                  have operationPresent : RuntimeOp.cacheSet name kind ∈ module.runtimeOperations :=
                    Array.mem_of_contains_eq_true operation
                  simp [routeOne, slotFound, functionFound, resultKind, operationPresent] at routed
                  split at routed
                  · split at routed <;> injection routed with outEq <;> subst out <;> rfl
                  · injection routed with outEq
                    subst out
                    rfl

private theorem route_preserves_imports
    (module : Fir.Wasm.Module) (names : Array Name) (out : Fir.Wasm.Module)
    (routed : Fir.Wasm.Emit.CachedExport.route module names = .ok out) :
    out.imports = module.imports := by
  have listAux : ∀ (xs : List Name) (before after : Fir.Wasm.Module),
      xs.foldlM routeOne before = .ok after → after.imports = before.imports := by
    intro xs
    induction xs with
    | nil =>
        intro before after done
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at done
        cases done
        rfl
    | cons name rest ih =>
        intro before after done
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at done
        cases step : routeOne before name with
        | error error => simp [step] at done
        | ok next =>
            have restDone : rest.foldlM routeOne next = .ok after := by
              simpa [step, pure, Except.pure, Bind.bind, Except.bind] using done
            exact (ih next after restDone).trans (routeOne_preserves_imports before name next step)
  have listRouted : names.toList.foldlM routeOne module = .ok out := by
    change names.foldlM routeOne module = .ok out at routed
    rw [← Array.foldlM_toList] at routed
    exact routed
  exact listAux names.toList module out listRouted

private theorem route_preserves_initializers
    (module : Fir.Wasm.Module) (names : Array Name) (out : Fir.Wasm.Module)
    (routed : Fir.Wasm.Emit.CachedExport.route module names = .ok out) :
    out.initializers = module.initializers := by
  have listAux : ∀ (xs : List Name) (before after : Fir.Wasm.Module),
      xs.foldlM routeOne before = .ok after → after.initializers = before.initializers := by
    intro xs
    induction xs with
    | nil =>
        intro before after done
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at done
        cases done
        rfl
    | cons name rest ih =>
        intro before after done
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at done
        cases step : routeOne before name with
        | error error => simp [step] at done
        | ok next =>
            have restDone : rest.foldlM routeOne next = .ok after := by
              simpa [step, pure, Except.pure, Bind.bind, Except.bind] using done
            exact (ih next after restDone).trans
              (Fir.Wasm.Emit.CachedExport.routeOne_preserves_initializers before name next step)
  have listRouted : names.toList.foldlM routeOne module = .ok out := by
    change names.foldlM routeOne module = .ok out at routed
    rw [← Array.foldlM_toList] at routed
    exact routed
  exact listAux names.toList module out listRouted

private theorem route_preserves_functionSize
    (module : Fir.Wasm.Module) (names : Array Name) (out : Fir.Wasm.Module)
    (routed : Fir.Wasm.Emit.CachedExport.route module names = .ok out) :
    module.functions.size ≤ out.functions.size := by
  have listAux : ∀ (xs : List Name) (before after : Fir.Wasm.Module),
      xs.foldlM routeOne before = .ok after → before.functions.size ≤ after.functions.size := by
    intro xs
    induction xs with
    | nil =>
        intro before after done
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at done
        cases done
        exact Nat.le_refl _
    | cons name rest ih =>
        intro before after done
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at done
        cases step : routeOne before name with
        | error error => simp [step] at done
        | ok next =>
            have restDone : rest.foldlM routeOne next = .ok after := by
              simpa [step, pure, Except.pure, Bind.bind, Except.bind] using done
            exact Nat.le_trans
              (Fir.Wasm.Emit.CachedExport.routeOne_functionSize_le before name next step)
              (ih next after restDone)
  have listRouted : names.toList.foldlM routeOne module = .ok out := by
    change names.foldlM routeOne module = .ok out at routed
    rw [← Array.foldlM_toList] at routed
    exact routed
  exact listAux names.toList module out listRouted

private structure RouteExtends (module out : Fir.Wasm.Module) : Prop where
  imports : out.imports = module.imports
  size : module.functions.size ≤ out.functions.size
  names : ∀ i, i < module.functions.size → out.functions[i]!.name = module.functions[i]!.name
  params : ∀ i, i < module.functions.size → out.functions[i]!.params = module.functions[i]!.params
  results : ∀ i, i < module.functions.size → out.functions[i]!.results = module.functions[i]!.results

private theorem routedExtends
    (module : Fir.Wasm.Module) (names : Array Name) (out : Fir.Wasm.Module)
    (routed : Fir.Wasm.Emit.CachedExport.route module names = .ok out) :
    RouteExtends module out := by
  refine ⟨route_preserves_imports module names out routed,
    route_preserves_functionSize module names out routed, ?_, ?_, ?_⟩
  · intro index below
    have outBelow : index < out.functions.size :=
      Nat.lt_of_lt_of_le below (route_preserves_functionSize module names out routed)
    have shape := Fir.Wasm.Emit.CachedExport.route_preserves_functionShape
      module names index out routed below
    change out.functions[index]?.map
        (fun function => (function.name, function.params, function.results)) =
      module.functions[index]?.map
        (fun function => (function.name, function.params, function.results)) at shape
    rw [Array.getElem?_eq_getElem outBelow, Array.getElem?_eq_getElem below] at shape
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at shape
    simpa [outBelow, below] using shape.1
  · intro index below
    have outBelow : index < out.functions.size :=
      Nat.lt_of_lt_of_le below (route_preserves_functionSize module names out routed)
    have shape := Fir.Wasm.Emit.CachedExport.route_preserves_functionShape
      module names index out routed below
    change out.functions[index]?.map
        (fun function => (function.name, function.params, function.results)) =
      module.functions[index]?.map
        (fun function => (function.name, function.params, function.results)) at shape
    rw [Array.getElem?_eq_getElem outBelow, Array.getElem?_eq_getElem below] at shape
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at shape
    simpa [outBelow, below] using shape.2.1
  · intro index below
    have outBelow : index < out.functions.size :=
      Nat.lt_of_lt_of_le below (route_preserves_functionSize module names out routed)
    have shape := Fir.Wasm.Emit.CachedExport.route_preserves_functionShape
      module names index out routed below
    change out.functions[index]?.map
        (fun function => (function.name, function.params, function.results)) =
      module.functions[index]?.map
        (fun function => (function.name, function.params, function.results)) at shape
    rw [Array.getElem?_eq_getElem outBelow, Array.getElem?_eq_getElem below] at shape
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at shape
    simpa [outBelow, below] using shape.2.2

private theorem RouteExtends.findFunction
    {module out : Fir.Wasm.Module} (e : RouteExtends module out)
    {name : Name} {function : Fir.Wasm.Function}
    (found : module.functions.find? (·.name == name) = some function) :
    ∃ routedFunction,
      out.functions.find? (·.name == name) = some routedFunction ∧
      routedFunction.params = function.params ∧ routedFunction.results = function.results := by
  have facts := Array.find?_eq_some_iff_getElem.mp found
  obtain ⟨index, below, rowEq, noEarlier⟩ := facts.2
  have routedBelow : index < out.functions.size := Nat.lt_of_lt_of_le below e.size
  have routedName : (out.functions[index]!.name == name) = true := by
    have rowEq' : module.functions[index]! = function := by simpa [below] using rowEq
    have nameEq : out.functions[index]!.name = function.name :=
      (e.names index below).trans (congrArg Fir.Wasm.Function.name rowEq')
    simpa [nameEq] using facts.1
  have routedNameUnbang : (out.functions[index].name == name) = true := by
    simpa [routedBelow] using routedName
  have routedFindUnbang : out.functions.find? (·.name == name) = some out.functions[index] := by
    apply Array.find?_eq_some_iff_getElem.mpr
    refine ⟨routedNameUnbang, index, routedBelow, rfl, ?_⟩
    intro earlier earlierBelow
    have sourceEarlierBelow : earlier < module.functions.size := Nat.lt_trans earlierBelow below
    have outEarlierBelow : earlier < out.functions.size :=
      Nat.lt_of_lt_of_le sourceEarlierBelow e.size
    have outNotName : (!(out.functions[earlier]!.name == name)) = true := by
      rw [e.names earlier sourceEarlierBelow]
      simpa [sourceEarlierBelow] using noEarlier earlier earlierBelow
    simpa [outEarlierBelow] using outNotName
  refine ⟨out.functions[index], routedFindUnbang, ?_, ?_⟩
  · have rowEq' : module.functions[index]! = function := by simpa [below] using rowEq
    have paramsEq : out.functions[index]!.params = module.functions[index]!.params :=
      e.params index below
    simpa [routedBelow, below] using paramsEq.trans (congrArg Fir.Wasm.Function.params rowEq')
  · have rowEq' : module.functions[index]! = function := by simpa [below] using rowEq
    have resultsEq : out.functions[index]!.results = module.functions[index]!.results :=
      e.results index below
    simpa [routedBelow, below] using resultsEq.trans (congrArg Fir.Wasm.Function.results rowEq')

private theorem RouteExtends.callSignature_known
    {module out : Fir.Wasm.Module} (e : RouteExtends module out)
    {name : Name} (known : module.callSignature? (.declaration name) ≠ none) :
    module.callSignature? (.declaration name) = out.callSignature? (.declaration name) := by
  cases imp : module.imports.find? (·.declaration? == some name) with
  | some imported => simp [Fir.Wasm.Module.callSignature?, e.imports, imp]
  | none =>
      cases function : module.functions.find? (·.name == name) with
      | none => simp [Fir.Wasm.Module.callSignature?, imp, function] at known
      | some sourceFunction =>
          obtain ⟨routedFunction, routedFound, paramsEq, resultsEq⟩ := e.findFunction function
          simp [Fir.Wasm.Module.callSignature?, imp, function, e.imports, routedFound,
            Fir.Wasm.Function.signature, paramsEq, resultsEq]

private theorem lowerWithTailCalls_callSignature
    {program : ImpureProgram} {lowered : Fir.Wasm.Module}
    (success : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (target : Fir.Wasm.CallTarget) :
    ∃ source, Fir.Wasm.lower program = .ok source ∧
      lowered.callSignature? target = source.callSignature? target := by
  obtain ⟨source, sourceLowered, importsEq, _exports, _initializers, _ops, functionsEq⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables success
  have signatureEq : lowered.callSignature? target =
      Fir.Wasm.Module.callSignature?
        ({ source with functions := source.functions.map (fun function =>
          (Fir.Wasm.Emit.TailCall.rewriteFunction function).1) } : Fir.Wasm.Module) target := by
    cases target with
    | runtime operation => simp [Fir.Wasm.Module.callSignature?, importsEq]
    | declaration name =>
        simp [Fir.Wasm.Module.callSignature?, importsEq, functionsEq]
  exact ⟨source, sourceLowered,
    signatureEq.trans (Fir.Wasm.Emit.TailCall.rewriteFunctions_preservesCallSignature source target)⟩

private theorem validatedInitializerParamsEmpty
    {source : Fir.Wasm.Module} {name : Name}
    (validated : Fir.Wasm.validateModule source = .ok ())
    (member : name ∈ source.initializers.toList) :
    ∀ signature, source.callSignature? (.declaration name) = some signature →
      signature.params.isEmpty := by
  have summary := Fir.Wasm.lazyCacheInitializersValid_of_validateModule validated
  unfold Fir.Wasm.Module.lazyCacheInitializersValid at summary
  simp only [Bool.and_eq_true] at summary
  have each := Array.all_eq_true'.mp summary.2 name (by simpa using member)
  intro signature selected
  have check : (signature.params.isEmpty && signature.results.size == 1) = true := by
    simpa [selected] using each
  have checkParts : signature.params.isEmpty = true ∧ (signature.results.size == 1) = true := by
    simpa only [Bool.and_eq_true_iff] using check
  exact checkParts.1

theorem hostedCacheInitializer_sourceKind
    {program : ImpureProgram} {entries : Array Name}
    {lowered routed : Fir.Wasm.Module} {name : Name} {kind : Fir.Wasm.AbiKind}
    (lowerSuccess : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (routeSuccess : Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed)
    (namesUnique : program.NamesUnique)
    (paramsUnique : ∀ declaration ∈ program.decls,
      (declaration.params.toList.map (fun parameter => parameter.fvarId.name)).Nodup)
    (typeOf : ∀ declaration ∈ program.decls,
      ∃ ty, ImpureType.ofExpr? declaration.type = some ty)
    (initializer : name ∈ routed.initializers)
    (selected : (routed.callSignature? (.declaration name)).bind
      (·.results[0]?) = some kind) :
    ∃ declaration ty,
      program.findDecl? name = some declaration ∧
      ImpureType.ofExpr? declaration.type = some ty ∧
      Fir.Wasm.effectiveDeclarationResultKind? declaration = some kind ∧
      declaration.params.isEmpty := by
  obtain ⟨source, sourceLowered, _importsEq, _exportsEq, initializersEq, _opsEq, _functionsEq⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have routeInitializers := route_preserves_initializers lowered entries routed routeSuccess
  have sourceInitializerEq : routed.initializers = source.initializers :=
    routeInitializers.trans initializersEq
  have sourceInitializerArray : name ∈ source.initializers := by
    rw [← sourceInitializerEq]
    exact initializer
  have sourceInitializer : name ∈ source.initializers.toList := by
    exact Array.mem_toList_iff.mpr sourceInitializerArray
  obtain ⟨validatedSource, lowerValidated, valid⟩ :=
    (Fir.Compiler.Coverage.lowerWithTailCalls_success_iff program).mp
      ⟨lowered, lowerSuccess⟩
  have sameSource : validatedSource = source :=
    Except.ok.inj (lowerValidated.symm.trans sourceLowered)
  subst validatedSource
  obtain ⟨rawKind, rawSelected⟩ :=
    Fir.Wasm.initializerResultKind_of_validateModule valid sourceInitializer
  have rawKnown : source.callSignature? (.declaration name) ≠ none := by
    intro absent
    rw [absent] at rawSelected
    simp at rawSelected
  obtain ⟨callSource, callLowered, loweredCallEq⟩ := lowerWithTailCalls_callSignature lowerSuccess
    (.declaration name)
  have sameCallSource : callSource = source :=
    Except.ok.inj (callLowered.symm.trans sourceLowered)
  subst callSource
  have loweredKnown : lowered.callSignature? (.declaration name) ≠ none := by
    rw [loweredCallEq]
    exact rawKnown
  have routeExtension := routedExtends lowered entries routed routeSuccess
  have routedCallEq := routeExtension.callSignature_known loweredKnown
  have sourceRoutedCallEq : source.callSignature? (.declaration name) =
      routed.callSignature? (.declaration name) :=
    loweredCallEq.symm.trans routedCallEq
  have selectedSource : (source.callSignature? (.declaration name)).bind
      (·.results[0]?) = some kind := by
    rw [sourceRoutedCallEq]
    exact selected
  exact sourceDeclaration_of_callSignatureResult sourceLowered namesUnique paramsUnique typeOf
    (validatedInitializerParamsEmpty valid sourceInitializer) selectedSource

/-- The physical slots use exactly the source cache ordering. -/
theorem hostedArtifact_initializers_eq
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {artifact : FirTalos.HostedArtifact}
    (compiled : FirTalos.hostedBackend.compile program entries = .ok artifact) :
    artifact.symbolic.initializers = Fir.Wasm.cachedDeclarationNames program := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route compiled
  obtain ⟨source, sourceSuccess, _imports, _exports, initializers, _operations, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have rawInitializers := (Fir.Compiler.Coverage.lower_success_field_equations sourceSuccess).2.1
  have routedInitializers := route_preserves_initializers lowered entries artifact.symbolic routeSuccess
  exact routedInitializers.trans (initializers.trans rawInitializers)

end FirTalos.HostedSteps
