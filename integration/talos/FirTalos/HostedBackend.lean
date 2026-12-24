import Fir.Compiler.Contract
import Fir.Compiler.ContractProbes
import FirTalos.Correctness.Exports

/-!
# Concrete hosted backend boundary

This file packages the exact symbolic module sent to the Talos adapter beside
the adapted module that Talos executes. Hosted export lookup starts from the
original Lean `Name`, resolves it through Talos's real `findExport`, and keeps
the source-map function origin with the physical function signature.
-/

namespace FirTalos

open Lean Lean.Compiler Fir.Compiler

/-- The symbolic input and the concrete output of the designated adapter. -/
structure HostedArtifact where
  symbolic : Fir.Wasm.Module
  adapted : AdaptedModule
  adaptedFromSource : FirTalos.adapt symbolic Fir.Wasm.Symbol.spelling = .ok adapted

/-- An export records both the source `Name` used by FIR and the unified
function index returned by Talos's actual export lookup. -/
structure HostedExport where
  sourceName : Name
  functionIndex : Nat
  sourceIndex : Nat
  symbolicFunction : Fir.Wasm.Function

abbrev HostedAbi := Wasm.FuncType

private def checkedParamRows (program : Fir.LeanIR.ImpureProgram)
    (declaration : Lean.Compiler.LCNF.Decl .impure)
    (params : List (Lean.Compiler.LCNF.Param .impure)) :
    Except Fir.Wasm.CompileError (List (FVarId × Fir.Wasm.AbiKind)) :=
  params.mapM fun parameter => do
    let kind ← Fir.Wasm.checkedDeclarationParamKind program declaration parameter
    pure (parameter.fvarId, kind)

/-- The source signature selected by FIR lowering for a named declaration.
Void declaration parameters retain Lean's physical erased lane, and a
straight-line declaration may use FIR's checked refined result lane. -/
def sourceEntryAbi? (program : Fir.LeanIR.ImpureProgram) (entry : Name) :
    Option HostedAbi := do
  let declaration ← program.findDecl? entry
  let params ← (checkedParamRows program declaration declaration.params.toList).toOption
  let results ← match Fir.Wasm.effectiveDeclarationResultKind? declaration with
    | some kind => some [abiKind kind]
    | none => match Fir.Wasm.resultKinds declaration.type with
      | .ok kinds => some (kinds.toList.map abiKind)
      | .error _ => none
  pure { params := params.map (abiKind ∘ Prod.snd), results }

/-- The physical signature produced from a symbolic FIR function. -/
def symbolicFunctionAbi (function : Fir.Wasm.Function) : HostedAbi :=
  { params := function.params.toList.map (abiKind ∘ Prod.snd)
    results := function.results.toList.map abiKind }

private theorem pairwise_map_name_nodup {α : Type} (name : α → Name) :
    ∀ (values : List α), List.Pairwise (fun left right => name left ≠ name right) values →
      (values.map name).Nodup := by
  intro values
  induction values with
  | nil => intro pairwise; simp
  | cons head rest ih =>
      intro pairwise
      have pair := List.pairwise_cons.mp pairwise
      apply List.nodup_cons.mpr
      constructor
      · intro member
        rcases List.mem_map.mp member with ⟨value, valueMember, sameName⟩
        exact (pair.1 value valueMember) sameName.symm
      · exact ih pair.2

/-- The exact `TargetModel.abi` premise flows through `checkModule_sound` to
declaration hygiene. Hygiene checks the declaration parameters together with
the code binders, so the parameter prefix is unique by FVarId name. -/
theorem checkedModule_declarationParams_nodup
    {module : Fir.LeanIR.Spec.Module} {entry : Name}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    (checked : Fir.LeanIR.Spec.checkModule .bits32 module)
    (found : module.program.findDecl? entry = some declaration) :
    (declaration.params.toList.map (fun parameter => parameter.fvarId.name)).Nodup := by
  have moduleWf := Fir.LeanIR.Spec.checkModule_sound checked
  have programHygienic := moduleWf.typed.hygiene
  unfold Fir.LeanIR.Program.ImpureHygienic at programHygienic
  have declarationMember : declaration ∈ module.program.decls := by
    simpa [Fir.LeanIR.Program.findDecl?] using
      Array.mem_of_find?_eq_some found
  have declarationHygienic : Fir.LeanIR.ImpureHygiene.declHygienic declaration = true :=
    (Array.all_eq_true_iff_forall_mem.mp programHygienic) declaration declarationMember
  have bindersUnique :=
    Fir.LeanIR.ImpureHygiene.declHygienic_binderNamesUnique declarationHygienic
  change List.Pairwise (fun left right =>
    left.name ≠ right.name) (Fir.LeanIR.ImpureHygiene.declBinders declaration) at bindersUnique
  have parameterNames : List.Pairwise
      (fun left right => left.name ≠ right.name)
      (Fir.LeanIR.ImpureHygiene.paramIds declaration.params) := by
    cases valueEq : declaration.value with
    | extern attr =>
        simpa [Fir.LeanIR.ImpureHygiene.declBinders,
          Fir.LeanIR.ImpureHygiene.paramIds, valueEq] using bindersUnique
    | code code =>
        have allPairwise : List.Pairwise
            (fun left right => left.name ≠ right.name)
            (Fir.LeanIR.ImpureHygiene.paramIds declaration.params ++
              Fir.LeanIR.ImpureHygiene.codeBinders code) := by
          simpa [Fir.LeanIR.ImpureHygiene.declBinders,
            Fir.LeanIR.ImpureHygiene.paramIds, valueEq] using bindersUnique
        exact (List.pairwise_append.mp allPairwise).1
  have parameterNameNodup := pairwise_map_name_nodup (fun id => id.name)
    (Fir.LeanIR.ImpureHygiene.paramIds declaration.params) parameterNames
  unfold Fir.LeanIR.ImpureHygiene.paramIds at parameterNameNodup
  have namesMapEq :
      declaration.params.toList.map (fun parameter => parameter.fvarId.name) =
        (declaration.params.toList.map (fun parameter => parameter.fvarId)).map
          (fun id => id.name) := by
    induction declaration.params.toList with
    | nil => rfl
    | cons parameter rest ih => simp [ih]
  rw [namesMapEq]
  exact parameterNameNodup

private def foldCheckedParams (program : Fir.LeanIR.ImpureProgram)
    (declaration : Lean.Compiler.LCNF.Decl .impure) :
    List (Lean.Compiler.LCNF.Param .impure) → Fir.Wasm.LocalKinds →
      Except Fir.Wasm.CompileError Fir.Wasm.LocalKinds
  | [], locals => .ok locals
  | parameter :: rest, locals => do
      let kind ← Fir.Wasm.checkedDeclarationParamKind program declaration parameter
      foldCheckedParams program declaration rest
        (Fir.Wasm.insertLocal locals parameter.fvarId kind)

private theorem foldCheckedParams_spec (program : Fir.LeanIR.ImpureProgram)
    (declaration : Lean.Compiler.LCNF.Decl .impure) :
    ∀ (params : List (Lean.Compiler.LCNF.Param .impure))
      (locals : Fir.Wasm.LocalKinds),
      (params.map fun parameter => parameter.fvarId.name).Nodup →
      (∀ parameter ∈ params, ∀ row ∈ locals,
        parameter.fvarId.name ≠ row.1.name) →
      foldCheckedParams program declaration params locals =
        (checkedParamRows program declaration params).map
          (fun rows => rows.reverse ++ locals) := by
  intro params
  induction params with
  | nil =>
      intro locals unique fresh
      rfl
  | cons parameter rest ih =>
      intro locals unique fresh
      have notMem : parameter.fvarId.name ∉ rest.map (fun next => next.fvarId.name) :=
        (List.nodup_cons.mp unique).1
      have restUnique : (rest.map fun next => next.fvarId.name).Nodup :=
        (List.nodup_cons.mp unique).2
      cases kindResult : Fir.Wasm.checkedDeclarationParamKind program declaration parameter with
      | error error =>
          simp [foldCheckedParams, checkedParamRows, kindResult, List.mapM_cons,
            Bind.bind, Except.bind, Except.map, pure, Except.pure]
      | ok kind =>
          have insertHead : Fir.Wasm.insertLocal locals parameter.fvarId kind =
              (parameter.fvarId, kind) :: locals := by
            unfold Fir.Wasm.insertLocal
            have filterEq :
                locals.filter (fun row => row.fst.name != parameter.fvarId.name) = locals := by
              apply List.filter_eq_self.mpr
              intro row rowMem
              have nameNe : row.fst.name ≠ parameter.fvarId.name :=
                Ne.symm (fresh parameter (by simp) row rowMem)
              simpa [nameNe]
            rw [filterEq]
          have restFresh : ∀ next ∈ rest, ∀ row ∈
              (parameter.fvarId, kind) :: locals, next.fvarId.name ≠ row.1.name := by
            intro next nextMem row rowMem
            rcases List.mem_cons.mp rowMem with same | old
            · subst row
              intro namesEq
              exact notMem (List.mem_map.mpr ⟨next, nextMem, namesEq⟩)
            · exact fresh next (by simp [nextMem]) row old
          simp only [foldCheckedParams, kindResult, Bind.bind, Except.bind, pure, Except.pure]
          rw [insertHead]
          rw [ih ((parameter.fvarId, kind) :: locals) restUnique restFresh]
          have rowsCons : checkedParamRows program declaration (parameter :: rest) =
              (checkedParamRows program declaration rest).map
                (List.cons (parameter.fvarId, kind)) := by
            unfold checkedParamRows
            rw [List.mapM_cons]
            cases restRows : rest.mapM (fun next => do
                let nextKind ← Fir.Wasm.checkedDeclarationParamKind program declaration next
                pure (next.fvarId, nextKind)) with
            | error error =>
                simp [kindResult, Bind.bind, Except.bind, Except.map, pure, Except.pure]
            | ok rows =>
                simp [kindResult, Bind.bind, Except.bind, Except.map, pure, Except.pure]
          rw [rowsCons]
          cases restRows : checkedParamRows program declaration rest with
          | error error => simp [restRows, Except.map, List.reverse_cons, List.append_assoc]
          | ok rows => simp [restRows, Except.map, List.reverse_cons, List.append_assoc]

private theorem foldCheckedParams_eq_foldlM (program : Fir.LeanIR.ImpureProgram)
    (declaration : Lean.Compiler.LCNF.Decl .impure) :
    ∀ (params : List (Lean.Compiler.LCNF.Param .impure))
      (locals : Fir.Wasm.LocalKinds),
      foldCheckedParams program declaration params locals =
        params.foldlM (fun current parameter => do
          let kind ← Fir.Wasm.checkedDeclarationParamKind program declaration parameter
          pure (Fir.Wasm.insertLocal current parameter.fvarId kind)) locals := by
  intro params
  induction params with
  | nil => intro locals; rfl
  | cons parameter rest ih =>
      intro locals
      cases kindResult : Fir.Wasm.checkedDeclarationParamKind program declaration parameter with
      | error error =>
          simp [foldCheckedParams, List.foldlM_cons, kindResult,
            Bind.bind, Except.bind, pure, Except.pure]
      | ok kind =>
          simp only [foldCheckedParams, List.foldlM_cons, kindResult,
            Bind.bind, Except.bind, pure, Except.pure]
          exact ih (Fir.Wasm.insertLocal locals parameter.fvarId kind)

private theorem addDeclarationParams_checkedRows
    {program : Fir.LeanIR.ImpureProgram}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    (unique : (declaration.params.toList.map
      (fun parameter => parameter.fvarId.name)).Nodup) :
    Fir.Wasm.addDeclarationParams program declaration =
      (checkedParamRows program declaration declaration.params.toList).map
        (fun rows => rows.reverse) := by
  unfold Fir.Wasm.addDeclarationParams
  rw [← Array.foldlM_toList]
  rw [← foldCheckedParams_eq_foldlM program declaration declaration.params.toList []]
  simpa [List.append_nil] using
    foldCheckedParams_spec program declaration declaration.params.toList [] unique
      (by intro parameter member row rowMember; simp at rowMember)

private theorem sourceEntryAbi_of_loweredFields
    {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    {parameterLocals : Fir.Wasm.LocalKinds} {abiResults : Array Fir.Wasm.AbiKind}
    {function : Fir.Wasm.Function}
    (found : program.findDecl? entry = some declaration)
    (unique : (declaration.params.toList.map
      (fun parameter => parameter.fvarId.name)).Nodup)
    (paramsAdded : Fir.Wasm.addDeclarationParams program declaration = .ok parameterLocals)
    (resultsSelected :
      match Fir.Wasm.effectiveDeclarationResultKind? declaration with
      | some kind => abiResults = #[kind]
      | none => Fir.Wasm.resultKinds declaration.type = .ok abiResults)
    (functionParams : function.params = parameterLocals.reverse.toArray)
    (functionResults : function.results = abiResults) :
    sourceEntryAbi? program entry = some (symbolicFunctionAbi function) := by
  have rowsEquation := addDeclarationParams_checkedRows
    (program := program) (declaration := declaration) unique
  rw [paramsAdded] at rowsEquation
  cases parameterRowsEq : checkedParamRows program declaration declaration.params.toList with
  | error error =>
      simp [parameterRowsEq, Except.map] at rowsEquation
  | ok rows =>
      have localsEq : parameterLocals = rows.reverse := by
        simpa [parameterRowsEq, Except.map] using rowsEquation
      have paramsEq :
          function.params.toList.map (abiKind ∘ Prod.snd) =
            rows.map (abiKind ∘ Prod.snd) := by
        rw [functionParams, localsEq]
        simp [List.reverse_reverse, List.toList_toArray]
      cases effective : Fir.Wasm.effectiveDeclarationResultKind? declaration with
      | some kind =>
          have resultsEq : abiResults = #[kind] := by simpa [effective] using resultsSelected
          have functionResultEq : function.results = #[kind] := functionResults.trans resultsEq
          simp [sourceEntryAbi?, found, parameterRowsEq, Except.toOption, paramsEq,
            functionResultEq, symbolicFunctionAbi, effective]
      | none =>
          cases resultKinds : Fir.Wasm.resultKinds declaration.type with
          | error error =>
              simp [effective, resultKinds] at resultsSelected
          | ok results =>
              have selectedEq : results = abiResults := by
                exact Except.ok.inj (resultKinds.symm.trans (by simpa [effective] using resultsSelected))
              have functionResultEq : function.results = results :=
                functionResults.trans selectedEq.symm
              simp [sourceEntryAbi?, found, parameterRowsEq, Except.toOption, paramsEq,
                functionResultEq, symbolicFunctionAbi, effective, resultKinds]

/-- The honest source-declaration ABI relation consumed by
`TargetModel.abi`. -/
def HostedAbiMatches (abi : HostedAbi) (module : Fir.LeanIR.Spec.Module)
    (entry : Name) : Prop :=
  sourceEntryAbi? module.program entry = some abi

/-- Use the exact production adapter and preserve its symbolic input. -/
def adaptHosted (source : Fir.Wasm.Module) : Except String HostedArtifact := do
  match adaptedResult : FirTalos.adapt source Fir.Wasm.Symbol.spelling with
  | .error error => throw (reprStr error)
  | .ok adapted =>
      return { symbolic := source, adapted, adaptedFromSource := adaptedResult }

private def originMatchesSourceName : Option FunctionOrigin → Name → Bool
  | some (.definition actual), expected => actual == expected
  | _, _ => false

/-- Resolve through Talos's concrete string export lookup, then retain the
source-map origin, unified function index and physical ABI. -/
def hostedLookupExport (artifact : HostedArtifact) (sourceName : Name) :
    Option (HostedExport × HostedAbi) := do
  let module := artifact.adapted.wasmModule
  let index ← module.findExport (Fir.Wasm.Symbol.spelling sourceName)
  let sourceIndex := index - module.imports.length
  let symbolicFunction ← artifact.symbolic.functions[sourceIndex]?
  if !originMatchesSourceName (artifact.adapted.sourceMap.origin? index) sourceName then
    none
  else pure ()
  if symbolicFunction.name != sourceName then none else pure ()
  let abi ← module.funcSig? index
  pure (HostedExport.mk sourceName index sourceIndex symbolicFunction, abi)

/-- The hosted backend uses `FirTalos.adapt` and the concrete Talos export and
function-signature tables. -/
def hostedBackend : TargetBackend .bits32 :=
  Fir.Compiler.Contract.hostedBackend adaptHosted hostedLookupExport

/-- A successful adapter run cannot identify two distinct exported source
names through the same Wasm string. This is established by Talos validation,
not assumed as an injectivity law for `Name.toString`. -/
theorem adapted_export_string_names_nodup
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok target) :
    (target.wasmModule.exports.map (·.name)).Nodup :=
  Correctness.valid_exportNames_nodup (Correctness.adapt_target_valid adapted)

/-- An adapted source export resolves to its exact unified function index by
the actual Talos lookup. -/
theorem adapted_lookup_export_index
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {name : Name} {index : Nat}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok target)
    (exported : name ∈ source.exports)
    (found : source.functions.findIdx? (·.name == name) = some index) :
    target.wasmModule.findExport (Fir.Wasm.Symbol.spelling name) =
      some (source.imports.size + index) :=
  Correctness.adapt_findExport_of_sourceExport adapted exported found

private theorem list_mapM_getElem?
    {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β} {index : Nat} {x : α},
      xs.mapM f = .ok ys → xs[index]? = some x →
      ∃ y, ys[index]? = some y ∧ f x = .ok y := by
  intro xs
  induction xs with
  | nil =>
      intro ys index x mapped found
      simp at found
  | cons head tail ih =>
      intro ys index x mapped found
      rw [List.mapM_cons] at mapped
      cases headMap : f head with
      | error error =>
          simp [headMap, Bind.bind, Except.bind] at mapped
      | ok headResult =>
          cases tailMap : tail.mapM f with
          | error error =>
              simp [headMap, tailMap, Bind.bind, Except.bind] at mapped
          | ok tailResults =>
              have ysEq : ys = headResult :: tailResults := by
                simpa [List.mapM_cons, headMap, tailMap,
                  Bind.bind, Except.bind, pure, Except.pure] using mapped.symm
              subst ys
              cases index with
              | zero =>
                  simp only [List.getElem?_cons_zero] at found
                  cases found
                  exact ⟨headResult, by simp, headMap⟩
              | succ index =>
                  simp only [List.getElem?_cons_succ] at found
                  obtain ⟨result, resultAt, functionResult⟩ := ih tailMap found
                  exact ⟨result, by simpa using resultAt, functionResult⟩

/-- Successful adaptation carries the symbolic function's exact physical
parameter and result lanes to Talos's unified function index. -/
theorem adapted_function_signature
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {index : Nat} {function : Fir.Wasm.Function}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok target)
    (atIndex : source.functions[index]? = some function) :
    target.wasmModule.funcSig? (source.imports.size + index) =
      some (symbolicFunctionAbi function) := by
  obtain ⟨functions, mapped, layout⟩ :=
    Correctness.adapt_preserves_module_layout adapted
  have atIndexList : source.functions.toList[index]? = some function := by
    simpa using atIndex
  obtain ⟨targetFunction, targetAt, adaptedFunction⟩ :=
    list_mapM_getElem? mapped atIndexList
  have signature := Correctness.function_preserves_signature adaptedFunction
  rw [layout]
  simp only [Wasm.Module.funcSig?]
  have importLength :
      (source.imports.toList.map FirTalos.importDecl).length = source.imports.size := by
    simp
  rw [importLength]
  simp only [Nat.add_sub_cancel_left, List.getElem?_map, targetAt]
  have noImportedFunction :
      source.imports.toList[source.imports.size + index]? = none := by
    apply List.getElem?_eq_none_iff.mpr
    simp
  simp only [noImportedFunction, Option.map_none]
  rcases signature with ⟨params, locals, results⟩
  simp [symbolicFunctionAbi, params, results]

private theorem adapt_sourceMap_eq
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok target) :
    target.sourceMap = {
      functionOrigins :=
        source.imports.map (FunctionOrigin.import ·.key) ++
          source.functions.map (FunctionOrigin.definition ·.name) } := by
  cases sourceValid : Fir.Wasm.validateModule source with
  | error error =>
      simp only [FirTalos.adapt, sourceValid, Bind.bind, Except.bind] at adapted
      contradiction
  | ok _ =>
      simp only [FirTalos.adapt, sourceValid, Bind.bind, Except.bind] at adapted
      cases functionsResult : source.functions.toList.mapM (FirTalos.function source) with
      | error error =>
          simp only [functionsResult] at adapted
          contradiction
      | ok functions =>
          rw [functionsResult] at adapted
          let exports := source.exports.toList.filterMap fun name =>
            (source.functions.findIdx? (·.name == name)).map fun index =>
              { name := Fir.Wasm.Symbol.spelling name,
                funcIdx := source.imports.size + index : Wasm.Export }
          let targetModule : Wasm.Module := {
            funcs := functions
            imports := source.imports.toList.map importDecl
            exports
            memory := source.memory.map fun memory =>
              { pagesMin := memory.pagesMin
                pagesMax := memory.pagesMax
                data := source.dataSegments.toList.map dataSegment }
            memoryExports := source.memory.toList.filterMap fun memory =>
              memory.exportName.map fun name => (name, 0)
            globals := globalDecls source }
          cases targetValid : targetModule.validate with
          | error message =>
              change (match targetModule.validate with
                | .ok _ => _
                | .error message => Except.error
                    (AdapterError.targetValidation message)) = Except.ok target at adapted
              rw [targetValid] at adapted
              contradiction
          | ok _ =>
              change (match targetModule.validate with
                | .ok _ => Except.ok {
                    wasmModule := targetModule
                    sourceMap := {
                      functionOrigins := source.imports.map (FunctionOrigin.import ·.key) ++
                        source.functions.map (FunctionOrigin.definition ·.name) } }
                | .error message => Except.error
                    (AdapterError.targetValidation message)) = Except.ok target at adapted
              rw [targetValid] at adapted
              injection adapted with targetEq
              cases targetEq
              rfl

/-- The adapter's source map pins a unified Talos function index back to the
exact symbolic declaration name. -/
theorem adapted_sourceMap_origin
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {index : Nat} {function : Fir.Wasm.Function}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok target)
    (atIndex : source.functions[index]? = some function) :
    target.sourceMap.origin? (source.imports.size + index) =
      some (.definition function.name) := by
  rw [adapt_sourceMap_eq adapted]
  unfold SourceMap.origin?
  rw [Array.getElem?_append_right]
  · have indexEq :
        source.imports.size + index -
          (source.imports.map (FunctionOrigin.import ·.key)).size = index := by
      simp
    rw [indexEq, Array.getElem?_map, atIndex]
    rfl
  · simp

/-- Actual hosted lookup returns the adapted physical signature of the
symbolic source function selected by the export index and source map. -/
theorem hostedLookupExport_of_adapted_function
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {entry : Name} {index : Nat} {function : Fir.Wasm.Function}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok target)
    (exported : entry ∈ source.exports)
    (found : source.functions.findIdx? (·.name == entry) = some index)
    (atIndex : source.functions[index]? = some function)
    (functionName : function.name = entry) :
    hostedLookupExport ⟨source, target, adapted⟩ entry =
      some (HostedExport.mk entry (source.imports.size + index) index function,
        symbolicFunctionAbi function) := by
  have importCount := Correctness.adapt_preserves_import_count adapted
  simp [hostedLookupExport,
    adapted_lookup_export_index adapted exported found,
    adapted_sourceMap_origin adapted atIndex, originMatchesSourceName, atIndex, functionName,
    adapted_function_signature adapted atIndex, importCount]

/-- The missing source-side bridge is stated against the exact post-lowering
symbolic module retained in the artifact. Its structural clauses name the
exported function and its index; the final clause asks that the declaration's
source ABI and the lowered function's physical ABI agree. -/
def LoweredEntryAbi (program : Fir.LeanIR.ImpureProgram) (entry : Name)
    (source : Fir.Wasm.Module) : Prop :=
  ∃ (index : Nat) (function : Fir.Wasm.Function),
    source.functions[index]? = some function ∧
    function.name = entry ∧
    source.functions.findIdx? (·.name == entry) = some index ∧
    entry ∈ source.exports ∧
    sourceEntryAbi? program entry = some (symbolicFunctionAbi function)

/-- The actual Talos ABI lookup satisfies the source declaration relation once
the retained symbolic module's function signature is linked to the LCNF
declaration. -/
theorem hostedAbiMatches_of_loweredEntryAbi
    {module : Fir.LeanIR.Spec.Module} {artifact : HostedArtifact}
    {entry : Name} {exp : HostedExport} {abi : HostedAbi}
    (lookup : hostedLookupExport artifact entry = some (exp, abi))
    (lowered : LoweredEntryAbi module.program entry artifact.symbolic) :
    HostedAbiMatches abi module entry := by
  obtain ⟨index, function, atIndex, functionName, found, exported, sourceAbi⟩ := lowered
  have concreteLookup := hostedLookupExport_of_adapted_function
    artifact.adaptedFromSource exported found atIndex functionName
  have pairEq :
      (exp, abi) =
        (HostedExport.mk entry (artifact.symbolic.imports.size + index) index function,
          symbolicFunctionAbi function) :=
    Option.some.inj (lookup.symm.trans concreteLookup)
  have abiEq : abi = symbolicFunctionAbi function := congrArg Prod.snd pairEq
  exact abiEq ▸ sourceAbi

/-- `TargetModel.abi` for the hosted backend, quantified over every compiled
artifact. The only remaining premise is the precise source-lowering bridge
captured by `LoweredEntryAbi`. -/
theorem hostedBackend_abi
    {module : Fir.LeanIR.Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact hostedBackend module.program entries entry)
    (lowered : LoweredEntryAbi module.program entry artifact.artifact.symbolic) :
    HostedAbiMatches artifact.abi module entry := by
  exact hostedAbiMatches_of_loweredEntryAbi artifact.exported lowered

private def hostedLookupCarriesOrigin (artifact : HostedArtifact) (name : Name) : Bool :=
  match hostedLookupExport artifact name with
  | none => false
  | some (exp, abi) =>
      exp.sourceName == name && exp.symbolicFunction.name == name &&
      artifact.adapted.sourceMap.origin? exp.functionIndex == some (.definition name) &&
      artifact.adapted.wasmModule.findExport (Fir.Wasm.Symbol.spelling name) ==
        some exp.functionIndex &&
      exp.functionIndex == artifact.adapted.wasmModule.imports.length + exp.sourceIndex &&
      artifact.symbolic.functions[exp.sourceIndex]? == some exp.symbolicFunction &&
      abi == symbolicFunctionAbi exp.symbolicFunction

/-- Regression for two distinct names with the same pretty spelling. The
production hosted compiler keeps both requested exports distinct and each
lookup retains its exact symbolic function origin. -/
private def hostedCollisionNameA : Name := .mkSimple "a».b"
private def hostedCollisionNameB : Name := .str (.mkSimple "a»") "b"

private def hostedCollisionProgram : Fir.LeanIR.ImpureProgram :=
  ⟨#[hostedCollisionNameA, hostedCollisionNameB].map fun name =>
    { Fir.Compiler.ContractProbes.constDecl with name }⟩

#guard Fir.Wasm.Symbol.spelling hostedCollisionNameA !=
  Fir.Wasm.Symbol.spelling hostedCollisionNameB

#guard match hostedBackend.compile hostedCollisionProgram
    #[hostedCollisionNameA, hostedCollisionNameB] with
  | .error _ => false
  | .ok artifact =>
      hostedLookupCarriesOrigin artifact hostedCollisionNameA &&
      hostedLookupCarriesOrigin artifact hostedCollisionNameB &&
      artifact.adapted.wasmModule.findExport (Fir.Wasm.Symbol.spelling hostedCollisionNameA) !=
        artifact.adapted.wasmModule.findExport (Fir.Wasm.Symbol.spelling hostedCollisionNameB)

end FirTalos
