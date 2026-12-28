import Batteries.Tactic.OpenPrivate
import Fir.Wasm.LoweredCalls
import Fir.Compiler.Contract
import Fir.Compiler.Coverage
import Fir.Compiler.ContractProbes
import Fir.Compiler.HeapClosures
import FirTalos.Correctness.Exports
import FirTalos.HostedRouting

/-!
# Concrete hosted backend boundary

This file packages the exact symbolic module sent to the Talos adapter beside
the adapted module that Talos executes. Hosted export lookup starts from the
original Lean `Name`, resolves it through Talos's real `findExport`, and keeps
the source-map function origin with the physical function signature.
-/

namespace FirTalos

open Lean Lean.Compiler Fir.Compiler
open private functionShape from Fir.Wasm.Emit.CachedExport
open private functionShapeAt from Fir.Wasm.Emit.CachedExport
open private routeOne from Fir.Wasm.Emit.CachedExport
open private singletonResult? from Fir.Wasm.Emit.CachedExport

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

private theorem pairwise_name_eq_of_mem {α : Type} (name : α → Name) :
    ∀ (values : List α), List.Pairwise (fun left right => name left ≠ name right) values →
      ∀ {left right}, left ∈ values → right ∈ values → name left = name right → left = right := by
  intro values
  induction values with
  | nil => intro pairwise left right leftMem; cases leftMem
  | cons head rest ih =>
      intro pairwise left right leftMem rightMem sameName
      have pair := List.pairwise_cons.mp pairwise
      rcases List.mem_cons.mp leftMem with leftHead | leftTail
      · subst left
        rcases List.mem_cons.mp rightMem with rightHead | rightTail
        · subst right; rfl
        · exact False.elim ((pair.1 right rightTail) sameName)
      · rcases List.mem_cons.mp rightMem with rightHead | rightTail
        · subst right
          exact False.elim ((pair.1 left leftTail) sameName.symm)
        · exact ih pair.2 leftTail rightTail sameName

private theorem findDecl_of_nameUnique_mem
    {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {declaration : Lean.Compiler.LCNF.Decl .impure}
    (namesUnique : program.NamesUnique)
    (member : declaration ∈ program.decls)
    (declarationName : declaration.name = entry) :
    program.findDecl? entry = some declaration := by
  cases found : program.findDecl? entry with
  | none =>
      have existsMatch :
          (program.decls.find? (fun candidate => candidate.name == entry)).isSome = true :=
        Array.find?_isSome.mpr ⟨declaration, member, by simp [declarationName]⟩
      unfold Fir.LeanIR.Program.findDecl? at found
      simp [found] at existsMatch
  | some existing =>
      unfold Fir.LeanIR.Program.findDecl? at found
      have foundFacts := Array.find?_eq_some_iff_getElem.mp found
      have existingName : existing.name = entry := by simpa using foundFacts.1
      have existingMember : existing ∈ program.decls := Array.mem_of_find?_eq_some found
      have existingListMember : existing ∈ program.decls.toList := by simpa using existingMember
      have declarationListMember : declaration ∈ program.decls.toList := by simpa using member
      have namesPairwise : List.Pairwise (fun left right => left.name ≠ right.name)
          program.decls.toList := by simpa [Fir.LeanIR.Program.NamesUnique] using namesUnique
      have same : existing = declaration := pairwise_name_eq_of_mem (fun d => d.name)
        program.decls.toList namesPairwise existingListMember declarationListMember
        (existingName.trans declarationName.symm)
      exact congrArg some same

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
              simp [nameNe]
            rw [filterEq]
          have restFresh : ∀ next ∈ rest, ∀ row ∈
              (parameter.fvarId, kind) :: locals, next.fvarId.name ≠ row.1.name := by
            intro next nextMem row rowMem
            rcases List.mem_cons.mp rowMem with same | old
            · subst row
              intro namesEq
              exact notMem (List.mem_map.mpr ⟨next, nextMem, namesEq⟩)
            · exact fresh next (by simp [nextMem]) row old
          simp only [foldCheckedParams, kindResult, Bind.bind, Except.bind]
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
          | error error => simp [Except.map]
          | ok rows => simp [Except.map, List.reverse_cons, List.append_assoc]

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
        simp [List.reverse_reverse]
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

private theorem sourceEntryAbi_of_lowerDecl_success
    {module : Fir.LeanIR.Spec.Module} {entry : Name}
    {declaration : Lean.Compiler.LCNF.Decl .impure} {code : Lean.Compiler.LCNF.Code .impure}
    {function : Fir.Wasm.Function} {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (Lean.Compiler.LCNF.Decl .impure))}
    (checked : Fir.LeanIR.Spec.checkModule .bits32 module)
    (declarationMember : declaration ∈ module.program.decls)
    (declarationName : declaration.name = entry)
    (isCode : declaration.value = .code code)
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates module.program cachedDeclarations
      closureCandidates? declaration = .ok (some function)) :
    sourceEntryAbi? module.program entry = some (symbolicFunctionAbi function) := by
  have namesUnique := (Fir.LeanIR.Spec.checkModule_sound checked).typed.names
  have found := findDecl_of_nameUnique_mem namesUnique declarationMember declarationName
  obtain ⟨parameterLocals, abiResults, paramsAdded, resultsSelected,
      _functionName, functionParams, functionResults⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_signature isCode lowered
  exact sourceEntryAbi_of_loweredFields found
    (checkedModule_declarationParams_nodup checked found)
    paramsAdded resultsSelected functionParams functionResults

private theorem filterMapM_source_of_mem
    {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {ys : List β} {y : β}
    (mapped : xs.filterMapM f = .ok ys)
    (member : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok (some y) := by
  induction xs generalizing ys y with
  | nil =>
      simp only [List.filterMapM_nil, pure, Except.pure,
        Except.ok.injEq] at mapped
      subst ys
      simp at member
  | cons head tail ih =>
      cases headResult : f head with
      | error error =>
          simp only [List.filterMapM_cons, headResult, Bind.bind,
            Except.bind] at mapped
          contradiction
      | ok headOption =>
          cases tailResult : tail.filterMapM f with
          | error error =>
              cases headOption <;>
                simp only [List.filterMapM_cons, headResult, Bind.bind,
                  Except.bind, tailResult] at mapped <;> contradiction
          | ok mappedTail =>
              cases headOption with
              | none =>
                  simp only [List.filterMapM_cons, headResult,
                    Bind.bind, Except.bind, tailResult, Except.ok.injEq] at mapped
                  subst ys
                  obtain ⟨input, inputMem, selected⟩ := ih tailResult member
                  exact ⟨input, by simp [inputMem], selected⟩
              | some headValue =>
                  simp only [List.filterMapM_cons, headResult,
                    Bind.bind, Except.bind, tailResult, pure, Except.pure,
                    Except.ok.injEq] at mapped
                  subst ys
                  rcases List.mem_cons.mp member with rfl | tailMember
                  · exact ⟨head, by simp, headResult⟩
                  · obtain ⟨input, inputMem, selected⟩ := ih tailResult tailMember
                    exact ⟨input, by simp [inputMem], selected⟩

private theorem filterMapM_result_of_mem
    {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {ys : List β} {x : α}
    (mapped : xs.filterMapM f = .ok ys)
    (member : x ∈ xs) :
    ∃ result, f x = .ok result := by
  induction xs generalizing ys with
  | nil => simp at member
  | cons head tail ih =>
      cases headResult : f head with
      | error error =>
          simp only [List.filterMapM_cons, headResult, Bind.bind, Except.bind] at mapped
          contradiction
      | ok headOption =>
          cases tailResult : tail.filterMapM f with
          | error error =>
              cases headOption <;>
                simp only [List.filterMapM_cons, headResult, Bind.bind, Except.bind,
                  tailResult] at mapped <;> contradiction
          | ok mappedTail =>
              cases headOption with
              | none =>
                  simp only [List.filterMapM_cons, headResult, tailResult, Bind.bind,
                    Except.bind, Except.ok.injEq] at mapped
                  subst ys
                  rcases List.mem_cons.mp member with headEq | tailMember
                  · subst x
                    exact ⟨none, headResult⟩
                  · obtain ⟨result, resultEq⟩ := ih tailResult tailMember
                    exact ⟨result, resultEq⟩
              | some value =>
                  simp only [List.filterMapM_cons, headResult, tailResult, Bind.bind,
                    Except.bind, pure, Except.pure, Except.ok.injEq] at mapped
                  subst ys
                  rcases List.mem_cons.mp member with headEq | tailMember
                  · subst x
                    exact ⟨some value, headResult⟩
                  · obtain ⟨result, resultEq⟩ := ih tailResult tailMember
                    exact ⟨result, resultEq⟩

private theorem lowerCodeDecl_success_isSome
    {program : Fir.LeanIR.ImpureProgram} {declaration : Lean.Compiler.LCNF.Decl .impure}
    {code : Lean.Compiler.LCNF.Code .impure} {result : Option Fir.Wasm.Function}
    (isCode : declaration.value = .code code)
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program
      (Fir.Wasm.cachedDeclarationNames program) none declaration = .ok result) :
    ∃ function, result = some function := by
  unfold Fir.Wasm.lowerDeclWithClosureCandidates at lowered
  rw [isCode] at lowered
  simp only [Bind.bind, Except.bind] at lowered
  cases paramsResult : Fir.Wasm.addDeclarationParams program declaration with
  | error error => simp [paramsResult] at lowered
  | ok params =>
      simp only [paramsResult] at lowered
      cases localsResult : Fir.Wasm.collectLocals [] code with
      | error error => simp [localsResult] at lowered
      | ok bodyLocals =>
          simp only [localsResult] at lowered
          cases refinedResult : Fir.Wasm.refineNamedCallLocalKinds program bodyLocals code with
          | error error => simp [refinedResult] at lowered
          | ok refinedLocals =>
              simp only [refinedResult] at lowered
              cases bodyResult : Fir.Wasm.compileCode
                  { program := program, localKinds := params.reverse ++ refinedLocals.reverse,
                    cachedDeclarations := Fir.Wasm.cachedDeclarationNames program,
                    closureCandidates? := none } code with
              | error error => simp [bodyResult] at lowered
              | ok body =>
                  simp only [bodyResult] at lowered
                  cases resultKind : Fir.Wasm.effectiveDeclarationResultKind? declaration with
                  | some kind =>
                      simp only [resultKind, pure, Except.pure,
                        Except.ok.injEq] at lowered
                      exact ⟨Fir.Wasm.Function.mk declaration.name params.reverse.toArray
                        #[kind] refinedLocals.reverse.toArray body, lowered.symm⟩
                  | none =>
                      cases resultKinds : Fir.Wasm.resultKinds declaration.type with
                      | error error => simp [resultKind, resultKinds] at lowered
                      | ok results =>
                          simp only [resultKind, resultKinds,
                            pure, Except.pure, Except.ok.injEq] at lowered
                          exact ⟨Fir.Wasm.Function.mk declaration.name params.reverse.toArray
                            results refinedLocals.reverse.toArray body, lowered.symm⟩

private theorem lower_functions_of_success
    {program : Fir.LeanIR.ImpureProgram} {source : Fir.Wasm.Module}
    (free : Fir.Wasm.ApplicationFree program)
    (lowered : Fir.Wasm.lower program = .ok source) :
    program.decls.filterMapM
        (Fir.Wasm.lowerDecl program
          (Fir.Wasm.cachedDeclarationNames program)) = .ok source.functions :=
  Fir.Wasm.applyFunctions_empty_of_lower free lowered

/-- With unique names, the function with the name of a declaration is its lowering. -/
theorem lowered_row_of_name
    {program : Fir.LeanIR.ImpureProgram} {source : Fir.Wasm.Module}
    (names : program.NamesUnique) (lowered : Fir.Wasm.lower program = .ok source)
    {function : Fir.Wasm.Function} (member : function ∈ source.functions)
    {decl : Lean.Compiler.LCNF.Decl .impure} (declMember : decl ∈ program.decls)
    (name : function.name = decl.name) :
    Fir.Wasm.lowerDeclWithClosureCandidates program
      (Fir.Wasm.cachedDeclarationNames program) none decl = .ok (some function) := by
  obtain ⟨other, otherMember, same, row⟩ :=
    Fir.Compiler.Coverage.lower_success_function_of_name lowered member declMember name
  have one := findDecl_of_nameUnique_mem names otherMember same
  rw [findDecl_of_nameUnique_mem names declMember rfl] at one
  cases one
  exact row

private theorem lower_success_has_code_row
    {program : Fir.LeanIR.ImpureProgram} {source : Fir.Wasm.Module}
    {declaration : Lean.Compiler.LCNF.Decl .impure} {code : Lean.Compiler.LCNF.Code .impure}
    (lowered : Fir.Wasm.lower program = .ok source)
    (declarationMember : declaration ∈ program.decls)
    (isCode : declaration.value = .code code) :
    ∃ function, Fir.Wasm.lowerDeclWithClosureCandidates program
      (Fir.Wasm.cachedDeclarationNames program) none declaration = .ok (some function) := by
  obtain ⟨declared, rows, _⟩ := Fir.Compiler.Coverage.lower_success_function_rows lowered
  have listRows :
      List.filterMapM
        (Fir.Wasm.lowerDecl program (Fir.Wasm.cachedDeclarationNames program))
        program.decls.toList = .ok declared.toList := by
    rw [← Array.toList_filterMapM]
    change Array.toList <$> program.decls.filterMapM (Fir.Wasm.lowerDeclWithClosureCandidates
      program (Fir.Wasm.cachedDeclarationNames program) none) = _
    rw [rows]
    rfl
  have declarationListMember : declaration ∈ program.decls.toList :=
    Array.mem_toList_iff.mpr declarationMember
  obtain ⟨result, declarationLowered⟩ :=
    filterMapM_result_of_mem listRows declarationListMember
  obtain ⟨function, resultSome⟩ := lowerCodeDecl_success_isSome isCode
    (by simpa [Fir.Wasm.lowerDecl] using declarationLowered)
  subst result
  exact ⟨function, by simpa [Fir.Wasm.lowerDecl] using declarationLowered⟩

private theorem routeOne_preserves_exports
    (module : Fir.Wasm.Module) (name : Name) (out : Fir.Wasm.Module)
    (routed : routeOne module name = .ok out) : out.exports = module.exports := by
  cases slotFound : module.initializers.findIdx? (· == name) with
  | none =>
      simp [routeOne, slotFound] at routed
      cases routed
      rfl
  | some slot =>
      cases functionFound : module.functions.findIdx? (·.name == name) with
      | none =>
          simp [routeOne, slotFound, functionFound] at routed
          cases routed
          rfl
      | some index =>
          cases resultKind :
              singletonResult? module.functions[index]!.results with
          | none =>
              simp [routeOne, slotFound, functionFound, resultKind] at routed
          | some kind =>
              cases operation : module.runtimeOperations.contains (.cacheSet name kind) with
              | false =>
                  have operationAbsent :
                      ¬ Fir.Wasm.RuntimeOp.cacheSet name kind ∈ module.runtimeOperations := by
                    intro member
                    have contains :
                        module.runtimeOperations.contains (.cacheSet name kind) = true :=
                      Array.contains_eq_true_of_mem member
                    rw [operation] at contains
                    contradiction
                  simp [routeOne, slotFound, functionFound, resultKind, operationAbsent] at routed
                  exfalso
                  change Except.error _ = Except.ok out at routed
                  cases routed
              | true =>
                  have operationPresent :
                      Fir.Wasm.RuntimeOp.cacheSet name kind ∈ module.runtimeOperations :=
                    Array.mem_of_contains_eq_true operation
                  simp [routeOne, slotFound, functionFound, resultKind, operationPresent] at routed
                  split at routed
                  · split at routed
                    · injection routed with outEq
                      subst out
                      rfl
                    · injection routed with outEq
                      subst out
                      rfl
                  · injection routed with outEq
                    subst out
                    rfl

private theorem routeList_preserves_exports (names : List Name)
    (module : Fir.Wasm.Module) (out : Fir.Wasm.Module)
    (routed : names.foldlM routeOne module = .ok out) :
    out.exports = module.exports := by
  induction names generalizing module out with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure] at routed
      have outEq := Except.ok.inj routed
      subst out
      rfl
  | cons name rest ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at routed
      cases step : routeOne module name with
      | error error => simp [step] at routed
      | ok next =>
          have restRouted : rest.foldlM routeOne next = .ok out := by
            simpa [step, pure, Except.pure, Bind.bind, Except.bind] using routed
          exact (ih next out restRouted).trans
            (routeOne_preserves_exports module name next step)

private theorem route_preserves_exports
    (module : Fir.Wasm.Module) (names : Array Name) (out : Fir.Wasm.Module)
    (routed : Fir.Wasm.Emit.CachedExport.route module names = .ok out) :
    out.exports = module.exports := by
  change names.foldlM routeOne module = .ok out at routed
  rw [← Array.foldlM_toList] at routed
  exact routeList_preserves_exports names.toList module out routed

/-- The honest source-declaration ABI relation consumed by
`TargetModel.abi`. -/
def HostedAbiMatches (abi : HostedAbi) (module : Fir.LeanIR.Spec.Module)
    (entry : Name) : Prop :=
  sourceEntryAbi? module.program entry = some abi

/-- The allocator finds the function and the descriptor of every partial application of the module.
A successful resolution of the hosts does not give this, because the hosts look up the tables only when
they run. The linker of the binary checks the same positions for the same operations. -/
def HostedSteps.ClosuresResolve (m : Fir.Wasm.Module) : Prop :=
  ∀ f arity fixed ks result, Fir.Wasm.RuntimeOp.partialApply f arity fixed ks result ∈ m.runtimeOperations →
    (Fir.Wasm.Concrete.SpecHeap.ClosureTables.ofModule m).resolves f ks = true

open HostedSteps (ClosuresResolve)

/-- The check for `ClosuresResolve`. -/
def closuresResolve (m : Fir.Wasm.Module) : Bool :=
  let tables := Fir.Wasm.Concrete.SpecHeap.ClosureTables.ofModule m
  m.runtimeOperations.all fun
    | .partialApply f _ _ ks _ => tables.resolves f ks
    | _ => true

theorem closuresResolve_iff {m : Fir.Wasm.Module} : closuresResolve m = true ↔ ClosuresResolve m := by
  unfold closuresResolve
  rw [Array.all_eq_true']
  constructor
  · intro all f arity fixed ks result used
    exact all _ used
  · intro all op used
    cases op <;> first | rfl | exact all _ _ _ _ _ used

/-- The property depends only on the closure tables and on the operations. -/
theorem HostedSteps.ClosuresResolve.of_tables {m n : Fir.Wasm.Module} (known : ClosuresResolve m)
    (dispatch : n.closureDispatch = m.closureDispatch) (descriptors : n.closureDescriptors = m.closureDescriptors)
    (operations : n.runtimeOperations = m.runtimeOperations) : ClosuresResolve n := by
  intro f arity fixed ks result used
  have resolves := known f arity fixed ks result (operations ▸ used)
  simpa only [Fir.Wasm.Concrete.SpecHeap.ClosureTables.ofModule, dispatch, descriptors, operations] using resolves

/-- Use the exact production adapter and preserve its symbolic input. Refuse closure tables that do not
fit the header of a closure. -/
def adaptHosted (source : Fir.Wasm.Module) : Except String HostedArtifact := do
  unless closuresResolve source do throw Fir.Compiler.Contract.hostedTooLargeError
  match adaptedResult : FirTalos.adapt source Fir.Wasm.Symbol.spelling with
  | .error error => throw (reprStr error)
  | .ok adapted =>
      return { symbolic := source, adapted, adaptedFromSource := adaptedResult }

private theorem adaptHosted_symbolic
    {source : Fir.Wasm.Module} {artifact : HostedArtifact}
    (adapted : adaptHosted source = .ok artifact) : artifact.symbolic = source ∧ ClosuresResolve source := by
  unfold adaptHosted at adapted
  cases fits : closuresResolve source with
  | false =>
    simp only [fits, Bool.false_eq_true, ↓reduceIte] at adapted
    cases adapted
  | true =>
    simp only [fits, ↓reduceIte] at adapted
    change (match _ : FirTalos.adapt source Fir.Wasm.Symbol.spelling with
      | .error error => throw (reprStr error)
      | .ok adapted => _) = _ at adapted
    split at adapted
    · contradiction
    · simp only [pure, Except.pure, Except.ok.injEq] at adapted
      cases adapted
      exact ⟨rfl, closuresResolve_iff.mp fits⟩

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

private theorem hostedLookupExport_source_fields
    {artifact : HostedArtifact} {entry : Name} {exp : HostedExport} {abi : HostedAbi}
    (lookup : hostedLookupExport artifact entry = some (exp, abi)) :
    ∃ index,
      artifact.adapted.wasmModule.findExport (Fir.Wasm.Symbol.spelling entry) = some index ∧
      artifact.symbolic.functions[exp.sourceIndex]? = some exp.symbolicFunction ∧
      exp.functionIndex = index ∧
      exp.sourceIndex = index - artifact.adapted.wasmModule.imports.length ∧
      exp.symbolicFunction.name = entry := by
  unfold hostedLookupExport at lookup
  cases findEq : artifact.adapted.wasmModule.findExport (Fir.Wasm.Symbol.spelling entry) with
  | none => simp [findEq] at lookup
  | some index =>
      cases functionAt : artifact.symbolic.functions[
          index - artifact.adapted.wasmModule.imports.length]? with
      | none => simp [findEq, functionAt] at lookup
      | some function =>
          cases origin : originMatchesSourceName
              (artifact.adapted.sourceMap.origin? index) entry with
          | false => simp [findEq, functionAt, origin] at lookup
          | true =>
              cases functionName : (function.name == entry) with
              | false =>
                  have functionNameNe : function.name ≠ entry := by
                    intro equal
                    subst entry
                    simp at functionName
                  simp [findEq, functionAt, origin, functionNameNe] at lookup
              | true =>
                  have functionNameEq : function.name = entry :=
                    beq_iff_eq.mp functionName
                  cases signature : artifact.adapted.wasmModule.funcSig? index with
                  | none => simp [findEq, functionAt, origin, signature] at lookup
                  | some actualAbi =>
                      simp [findEq, functionAt, origin, functionNameEq, signature] at lookup
                      rcases lookup with ⟨pairEq, _abiEq⟩
                      have indexEq : exp.functionIndex = index := by
                        exact (congrArg (fun hostedExport : HostedExport =>
                          hostedExport.functionIndex) pairEq).symm
                      have sourceIndexEq : exp.sourceIndex =
                          index - artifact.adapted.wasmModule.imports.length := by
                        exact (congrArg (fun hostedExport : HostedExport =>
                          hostedExport.sourceIndex) pairEq).symm
                      have functionEq : exp.symbolicFunction = function := by
                        exact (congrArg (fun hostedExport : HostedExport =>
                          hostedExport.symbolicFunction) pairEq).symm
                      refine ⟨index, rfl, ?_, indexEq, sourceIndexEq, ?_⟩
                      · simpa [sourceIndexEq, functionEq] using functionAt
                      · simpa [functionEq] using functionNameEq

/-- The hosted backend uses `FirTalos.adapt` and the concrete Talos export and
function-signature tables. -/
def hostedBackend : TargetBackend .bits32 :=
  Fir.Compiler.Contract.hostedBackend adaptHosted hostedLookupExport

private theorem hostedCompile_stages
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {artifact : HostedArtifact}
    (compiled : hostedBackend.compile program entries = .ok artifact) :
    ∃ lowered,
      Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok artifact.symbolic ∧
      ClosuresResolve artifact.symbolic := by
  change (do
    let lowered ← Fir.Compiler.Contract.lowerWithTailCalls program
    let routed ← Fir.Wasm.Emit.CachedExport.route lowered entries
    let adapted ← adaptHosted routed
    if entries.all (fun name => (hostedLookupExport adapted name).isSome) then
      return adapted
    else throw "missing requested export in adapted Wasm32 module") = .ok artifact at compiled
  cases lowerResult : Fir.Compiler.Contract.lowerWithTailCalls program with
  | error error => simp [lowerResult, Bind.bind, Except.bind] at compiled
  | ok lowered =>
      simp only [lowerResult, Bind.bind, Except.bind] at compiled
      cases routeResult : Fir.Wasm.Emit.CachedExport.route lowered entries with
      | error error => simp [routeResult] at compiled
      | ok routed =>
          simp only [routeResult] at compiled
          cases adapterResult : adaptHosted routed with
          | error error => simp [adapterResult] at compiled
          | ok adapted =>
              cases lookupResult :
                  entries.all (fun name => (hostedLookupExport adapted name).isSome) with
              | false => simp [adapterResult, lookupResult] at compiled
              | true =>
                  rw [adapterResult] at compiled
                  simp only [lookupResult, ↓reduceIte, pure, Except.pure] at compiled
                  have artifactEq : artifact = adapted := (Except.ok.inj compiled).symm
                  subst artifact
                  obtain ⟨symbolicEq, fits⟩ := adaptHosted_symbolic adapterResult
                  exact ⟨lowered, rfl, by simpa [symbolicEq] using routeResult, symbolicEq ▸ fits⟩

private theorem hostedCompile_lower_and_route
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {artifact : HostedArtifact}
    (compiled : hostedBackend.compile program entries = .ok artifact) :
    ∃ lowered,
      Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered ∧
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok artifact.symbolic := by
  obtain ⟨lowered, lower, route, _⟩ := hostedCompile_stages compiled
  exact ⟨lowered, lower, route⟩

/-- The hosted backend refuses a program whose closure tables do not resolve. -/
theorem HostedSteps.closuresResolve_of_compile
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {artifact : HostedArtifact}
    (compiled : hostedBackend.compile program entries = .ok artifact) : ClosuresResolve artifact.symbolic := by
  obtain ⟨_, _, _, fits⟩ := hostedCompile_stages compiled
  exact fits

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

private theorem adapted_export_lookup_source
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {entry : Name} {targetIndex : Nat}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok target)
    (found : target.wasmModule.findExport (Fir.Wasm.Symbol.spelling entry) =
      some targetIndex) :
    ∃ sourceIndex, entry ∈ source.exports ∧
      source.functions.findIdx? (·.name == entry) = some sourceIndex ∧
      targetIndex = source.imports.size + sourceIndex := by
  obtain ⟨_, _, layout⟩ := Correctness.adapt_preserves_module_layout adapted
  rw [layout] at found
  unfold Wasm.Module.findExport at found
  let targetExports := source.exports.toList.filterMap fun sourceName =>
    (source.functions.findIdx? (·.name == sourceName)).map fun sourceIndex =>
      { name := Fir.Wasm.Symbol.spelling sourceName,
        funcIdx := source.imports.size + sourceIndex : Wasm.Export }
  change (targetExports.find? (fun item =>
    decide (item.name = Fir.Wasm.Symbol.spelling entry))).map (·.funcIdx) =
      some targetIndex at found
  obtain ⟨item, itemFound, itemIndex⟩ := Option.map_eq_some_iff.mp found
  have itemFacts := List.find?_eq_some_iff_getElem.mp itemFound
  have itemName : item.name = Fir.Wasm.Symbol.spelling entry := of_decide_eq_true itemFacts.1
  rcases itemFacts.2 with ⟨position, positionBound, itemAt, _⟩
  have itemMember : item ∈ targetExports := by
    rw [← itemAt]
    exact List.getElem_mem positionBound
  rcases List.mem_filterMap.mp itemMember with ⟨sourceName, sourceMember, mapped⟩
  obtain ⟨sourceIndex, sourceIndexFound, itemEq⟩ := Option.map_eq_some_iff.mp mapped
  have sourceNameEq : sourceName = entry := by
    apply Fir.Wasm.Symbol.spelling_inj
    calc
      Fir.Wasm.Symbol.spelling sourceName = item.name := by
        simpa [targetExports] using congrArg Wasm.Export.name itemEq
      _ = Fir.Wasm.Symbol.spelling entry := itemName
  subst sourceName
  have sourceMemberArray : entry ∈ source.exports := by simpa using sourceMember
  exact ⟨sourceIndex, sourceMemberArray, sourceIndexFound,
    itemIndex.symm.trans (congrArg Wasm.Export.funcIdx itemEq).symm⟩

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

private theorem routed_index_shape_of_below
    {source lowered routed : Fir.Wasm.Module} {entries : Array Name}
    (lowerTables : lowered.functions = source.functions.map fun function =>
      (Fir.Wasm.Emit.TailCall.rewriteFunction function).1)
    (routedSuccessfully : Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed)
    {index : Nat} (below : index < source.functions.size) :
    ∃ sourceFunction routedFunction,
      source.functions[index]? = some sourceFunction ∧
      routed.functions[index]? = some routedFunction ∧
      routedFunction.name = sourceFunction.name ∧
      routedFunction.params = sourceFunction.params ∧
      routedFunction.results = sourceFunction.results := by
  have sourceAt : source.functions[index]? = some source.functions[index] := by
    simp [below]
  have loweredBelow : index < lowered.functions.size := by
    rw [lowerTables]
    simpa using below
  have loweredAt : lowered.functions[index]? =
      some ((Fir.Wasm.Emit.TailCall.rewriteFunction source.functions[index]).1) := by
    rw [lowerTables]
    simp [below]
  have routeShape := Fir.Wasm.Emit.CachedExport.route_preserves_functionShape
    lowered entries index routed routedSuccessfully loweredBelow
  unfold functionShapeAt at routeShape
  rw [loweredAt] at routeShape
  cases routedAt : routed.functions[index]? with
  | none => simp [routedAt] at routeShape
  | some routedFunction =>
      have shapeEq : functionShape routedFunction =
          functionShape ((Fir.Wasm.Emit.TailCall.rewriteFunction source.functions[index]).1) :=
        Option.some.inj (by simpa [routedAt] using routeShape)
      simp only [functionShape, Prod.mk.injEq] at shapeEq
      rcases shapeEq with ⟨routedName, routedParams, routedResults⟩
      rcases Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape source.functions[index]
        with ⟨nameEq, paramsEq, resultsEq, _localsEq⟩
      have finalName : routedFunction.name = source.functions[index].name := by
        exact routedName.trans nameEq
      have finalParams : routedFunction.params = source.functions[index].params := by
        exact routedParams.trans paramsEq
      have finalResults : routedFunction.results = source.functions[index].results := by
        exact routedResults.trans resultsEq
      refine ⟨source.functions[index], routedFunction, ?_, ?_, ?_, ?_, ?_⟩
      · exact sourceAt
      · rfl
      · exact finalName
      · exact finalParams
      · exact finalResults

private theorem hostedLookupExport_exists_of_sourceFunction
    {source lowered routed : Fir.Wasm.Module} {target : AdaptedModule}
    {entries : Array Name} {name : Name}
    (lowerTables : lowered.functions = source.functions.map fun function =>
      (Fir.Wasm.Emit.TailCall.rewriteFunction function).1)
    (lowerExports : lowered.exports = source.exports)
    (routedSuccessfully : Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed)
    (adaptedSuccessfully : FirTalos.adapt routed Fir.Wasm.Symbol.spelling = .ok target)
    (sourceExported : name ∈ source.exports)
    (sourceFunctionMember : ∃ function, function ∈ source.functions ∧ function.name = name) :
    ∃ exp abi,
      hostedLookupExport ⟨routed, target, adaptedSuccessfully⟩ name = some (exp, abi) := by
  obtain ⟨sourceFunction, sourceMember, sourceName⟩ := sourceFunctionMember
  obtain ⟨sourceIndex, sourceIndexBound, sourceIndexValue⟩ :=
    Array.mem_iff_getElem.mp sourceMember
  have routeShape := routed_index_shape_of_below lowerTables routedSuccessfully sourceIndexBound
  obtain ⟨shapeSourceFunction, routedFunction, shapeSourceAt, routedAt, routedName, _params,
      _results⟩ := routeShape
  have shapeSourceEq : shapeSourceFunction = sourceFunction := by
    obtain ⟨_bound, shapeSourceValue⟩ := Array.getElem?_eq_some_iff.mp shapeSourceAt
    exact shapeSourceValue.symm.trans sourceIndexValue
  have routedNameEq : routedFunction.name = name := by
    calc
      routedFunction.name = shapeSourceFunction.name := routedName
      _ = sourceFunction.name := by rw [shapeSourceEq]
      _ = name := sourceName
  have routePreservesExports := route_preserves_exports lowered entries routed routedSuccessfully
  have routedExported : name ∈ routed.exports := by
    rw [routePreservesExports, lowerExports]
    exact sourceExported
  obtain ⟨routedIndexBound, routedIndexValue⟩ := Array.getElem?_eq_some_iff.mp routedAt
  have routedFunctionMember : routedFunction ∈ routed.functions :=
    Array.mem_iff_getElem.mpr ⟨sourceIndex, routedIndexBound, routedIndexValue⟩
  have routedAny : routed.functions.any (fun function => function.name == name) = true :=
    Array.any_eq_true'.mpr ⟨routedFunction, routedFunctionMember, by simp [routedNameEq]⟩
  have routedFindIsSome :
      (routed.functions.findIdx? (·.name == name)).isSome = true := by
    simpa [Array.findIdx?_isSome] using routedAny
  cases routedFind : routed.functions.findIdx? (·.name == name) with
  | none => simp [routedFind] at routedFindIsSome
  | some index =>
      obtain ⟨indexBound, indexMatches, _earlier⟩ :=
        Array.findIdx?_eq_some_iff_getElem.mp routedFind
      have functionName : routed.functions[index].name = name :=
        beq_iff_eq.mp indexMatches
      have functionAt : routed.functions[index]? = some routed.functions[index] := by
        simp [indexBound]
      exact ⟨HostedExport.mk name (routed.imports.size + index) index routed.functions[index],
        symbolicFunctionAbi routed.functions[index],
        hostedLookupExport_of_adapted_function adaptedSuccessfully routedExported routedFind
          functionAt functionName⟩

/-- The declaration evidence used for routing and export lookup. It follows
from either supported entries or successful binary compilation. -/
def EntriesHaveCode (program : Fir.LeanIR.ImpureProgram) (entries : Array Name) : Prop :=
  ∀ name ∈ entries, ∃ d ∈ program.decls, d.name = name ∧ ∃ code, d.value = .code code

private theorem hostedBackend_allLookups_of_successful_stages
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {lowered routed : Fir.Wasm.Module} {target : AdaptedModule}
    (entriesHaveCode : EntriesHaveCode program entries)
    (lowerSuccess : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (routeSuccess : Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed)
    (adaptedSuccess : FirTalos.adapt routed Fir.Wasm.Symbol.spelling = .ok target) :
    entries.all (fun name =>
      (hostedLookupExport ⟨routed, target, adaptedSuccess⟩ name).isSome) = true := by
  obtain ⟨source, sourceLowered, _importsEq, lowerExports, _initializersEq,
      _runtimeOperationsEq, functionsEq⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  apply Array.all_eq_true'.mpr
  intro name nameMember
  obtain ⟨declaration, declarationMember, declarationName, code, isCode⟩ :=
    entriesHaveCode name (by simpa using nameMember)
  obtain ⟨function, declarationLowered⟩ :=
    lower_success_has_code_row sourceLowered declarationMember isCode
  have functionMember := Fir.Compiler.Coverage.lower_success_emitted_function_member
    sourceLowered declarationMember declarationLowered
  obtain ⟨_params, _results, _paramsAdded, _resultsSelected, emittedName, _functionParams,
      _functionResults⟩ := Fir.Compiler.Coverage.lowerDecl_code_success_signature
        isCode declarationLowered
  have functionName : function.name = name := emittedName.trans declarationName
  obtain ⟨foundExport, foundAbi, lookup⟩ := hostedLookupExport_exists_of_sourceFunction
    functionsEq lowerExports routeSuccess adaptedSuccess
    (functionName ▸ Fir.Compiler.Coverage.lower_success_exported_member
      sourceLowered declarationMember declarationLowered)
    ⟨function, functionMember, functionName⟩
  simp [lookup]

private theorem hostedCompile_of_successful_stages
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {lowered routed : Fir.Wasm.Module} {target : AdaptedModule}
    (entriesHaveCode : EntriesHaveCode program entries)
    (lowerSuccess : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (routeSuccess : Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed)
    (fits : ClosuresResolve routed)
    (adaptedSuccess : FirTalos.adapt routed Fir.Wasm.Symbol.spelling = .ok target) :
    hostedBackend.compile program entries = .ok ⟨routed, target, adaptedSuccess⟩ := by
  let artifact : HostedArtifact := ⟨routed, target, adaptedSuccess⟩
  have allLookups := hostedBackend_allLookups_of_successful_stages entriesHaveCode
    lowerSuccess routeSuccess adaptedSuccess
  have allLookupsArtifact :
      entries.all (fun name => (hostedLookupExport artifact name).isSome) = true := by
    simpa [artifact] using allLookups
  have adaptedHosted : adaptHosted routed = .ok artifact := by
    unfold adaptHosted
    simp only [closuresResolve_iff.mpr fits, ↓reduceIte]
    change (match _ : FirTalos.adapt routed Fir.Wasm.Symbol.spelling with
      | .error error => throw (reprStr error)
      | .ok adapted => _) = _
    split
    · simp_all [artifact]
    · rename_i adapted adapterResult
      have targetEq : target = adapted :=
        Except.ok.inj (adaptedSuccess.symm.trans adapterResult)
      subst target
      rfl
  change (do
    let lowered ← Fir.Compiler.Contract.lowerWithTailCalls program
    let routed ← Fir.Wasm.Emit.CachedExport.route lowered entries
    let adapted ← adaptHosted routed
    if entries.all (fun name => (hostedLookupExport adapted name).isSome) then
      return adapted
    else throw "missing requested export in adapted Wasm32 module") = .ok artifact
  rw [lowerSuccess]
  simp only [Bind.bind, Except.bind]
  simp only [routeSuccess, adaptedHosted, allLookupsArtifact, ↓reduceIte, pure, Except.pure]

/-- Every requested code entry produces a hosted `CompiledArtifact` once
the production lowerer, cache route, and Talos adapter return successfully.
All requested export lookups are derived from emitted code rows, the routed
function table, and the adapter's real export resolver. -/
theorem hostedBackend_compiles_and_resolves_of_code
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {entry : Name}
    {lowered routed : Fir.Wasm.Module} {target : AdaptedModule}
    (entriesHaveCode : EntriesHaveCode program entries)
    (entryMember : entry ∈ entries)
    (lowerSuccess : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (routeSuccess : Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed)
    (fits : ClosuresResolve routed)
    (adaptedSuccess : FirTalos.adapt routed Fir.Wasm.Symbol.spelling = .ok target) :
    Nonempty (CompiledArtifact hostedBackend program entries entry) := by
  let artifact : HostedArtifact := ⟨routed, target, adaptedSuccess⟩
  have compiled := hostedCompile_of_successful_stages entriesHaveCode
    lowerSuccess routeSuccess fits adaptedSuccess
  have allLookups := hostedBackend_allLookups_of_successful_stages entriesHaveCode
    lowerSuccess routeSuccess adaptedSuccess
  have entryLookup : (hostedLookupExport artifact entry).isSome = true := by
    simpa [artifact] using (Array.all_eq_true'.mp allLookups) entry entryMember
  cases lookupResult : hostedLookupExport artifact entry with
  | none => simp [lookupResult] at entryLookup
  | some result =>
      rcases result with ⟨exportSymbol, abi⟩
      exact ⟨{
        artifact := artifact
        exportSymbol := exportSymbol
        abi := abi
        compiled := compiled
        exported := lookupResult
      }⟩

theorem hostedBackend_compiles_and_resolves_of_successful_stages
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {entry : Name}
    {lowered routed : Fir.Wasm.Module} {target : AdaptedModule}
    (supportedEntries : Fir.Compiler.Contract.SupportedEntries program entries)
    (entryMember : entry ∈ entries)
    (lowerSuccess : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (routeSuccess : Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed)
    (fits : ClosuresResolve routed)
    (adaptedSuccess : FirTalos.adapt routed Fir.Wasm.Symbol.spelling = .ok target) :
    Nonempty (CompiledArtifact hostedBackend program entries entry) :=
  hostedBackend_compiles_and_resolves_of_code supportedEntries.2.2 entryMember
    lowerSuccess routeSuccess fits adaptedSuccess

theorem hostedRouteNamesHaveRows_of_lower_success
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {lowered : Fir.Wasm.Module}
    (entriesHaveCode : EntriesHaveCode program entries)
    (lowerSuccess : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered) :
    Fir.Wasm.Emit.CachedExport.RouteNamesHaveRows lowered entries.toList := by
  obtain ⟨raw, rawSuccess, _imports, _exports, _initializers, _operations, functionTable⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  intro name member
  obtain ⟨declaration, declarationMember, declarationName, code, isCode⟩ :=
    entriesHaveCode name (Array.mem_toList_iff.mp member)
  obtain ⟨function, declarationLowered⟩ := lower_success_has_code_row
    rawSuccess declarationMember isCode
  have functionMember := Fir.Compiler.Coverage.lower_success_emitted_function_member
    rawSuccess declarationMember declarationLowered
  have ⟨_params, _results, _paramsAdded, _resultsSelected, functionName,
      _functionParams, _functionResults⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_signature isCode declarationLowered
  let rewritten := (Fir.Wasm.Emit.TailCall.rewriteFunction function).1
  have rewrittenMember : rewritten ∈ raw.functions.map
      fun row => (Fir.Wasm.Emit.TailCall.rewriteFunction row).1 := by
    simpa [rewritten] using Array.mem_map_of_mem functionMember
  rw [← functionTable] at rewrittenMember
  have rewrittenName : rewritten.name = function.name := by
    simpa [rewritten] using
      (Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape function).1
  exact ⟨rewritten, rewrittenMember, rewrittenName.trans (functionName.trans declarationName)⟩

/-- Supported code entries give every route target a persistent function row.
The only remaining route premise is the producer fact that each matching
initializer row has its singleton result and registered cache-set operation. -/
theorem hostedBackend_route_success_of_lower_guard
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {lowered : Fir.Wasm.Module}
    (supportedEntries : Fir.Compiler.Contract.SupportedEntries program entries)
    (lowerSuccess : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (cacheGuard : Fir.Wasm.Emit.CachedExport.RouteNamesHaveCacheGuard
      lowered lowered.initializers entries.toList) :
    ∃ routed, Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed := by
  exact Fir.Wasm.Emit.CachedExport.route_success_of_guard lowered entries
    (hostedRouteNamesHaveRows_of_lower_success supportedEntries.2.2 lowerSuccess) cacheGuard

/-- The cache-route success premise can be discharged from the concrete
lowered initializer rows. Adaptation is still required to succeed on the
result returned by the route, and its closure tables have to resolve. -/
theorem hostedBackend_compiles_and_resolves_of_lower_guard
    {program : Fir.LeanIR.Spec.Module} {entries : Array Name} {entry : Name}
    (supportedEntries : Fir.Compiler.Contract.SupportedEntries program.program entries)
    (entryMember : entry ∈ entries)
    {lowered : Fir.Wasm.Module}
    (lowerSuccess : Fir.Compiler.Contract.lowerWithTailCalls program.program = .ok lowered)
    (cacheGuard : Fir.Wasm.Emit.CachedExport.RouteNamesHaveCacheGuard
      lowered lowered.initializers entries.toList)
    (adaptedAfterRoute : ∀ {routed},
      Fir.Wasm.Emit.CachedExport.route lowered entries = .ok routed →
      ClosuresResolve routed ∧ ∃ target, FirTalos.adapt routed Fir.Wasm.Symbol.spelling = .ok target) :
    Nonempty (CompiledArtifact hostedBackend program.program entries entry) := by
  obtain ⟨routed, routeSuccess⟩ := hostedBackend_route_success_of_lower_guard
    supportedEntries lowerSuccess cacheGuard
  obtain ⟨fits, target, adaptedSuccess⟩ := adaptedAfterRoute routeSuccess
  exact hostedBackend_compiles_and_resolves_of_successful_stages supportedEntries entryMember
    lowerSuccess routeSuccess fits adaptedSuccess

/-- Recover the checked source declaration and its exact pre-rewrite row.
An uncached entry exposes the rewritten body at the real lookup index. -/
theorem hostedCompiled_origin
    {module : Fir.LeanIR.Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact hostedBackend module.program entries entry)
    (checked : Fir.LeanIR.Spec.checkModule .bits32 module) :
    LoweredEntryAbi module.program entry artifact.artifact.symbolic ∧
      ∃ decl raw, module.program.findDecl? entry = some decl ∧
        Fir.Wasm.lowerDecl module.program (Fir.Wasm.cachedDeclarationNames module.program)
          decl = .ok (some raw) ∧
        (entry ∉ Fir.Wasm.cachedDeclarationNames module.program →
          artifact.exportSymbol.symbolicFunction =
            (Fir.Wasm.Emit.TailCall.rewriteFunction raw).1) := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route artifact.compiled
  obtain ⟨targetIndex, targetFind, functionAtLookup, _exportIndex, sourceIndexEq,
      functionName⟩ := hostedLookupExport_source_fields artifact.exported
  obtain ⟨finalIndex, finalExported, finalFind, targetIndexEq⟩ :=
    adapted_export_lookup_source artifact.artifact.adaptedFromSource targetFind
  have importCount := Correctness.adapt_preserves_import_count
    artifact.artifact.adaptedFromSource
  have finalSourceIndex : artifact.exportSymbol.sourceIndex = finalIndex := by
    rw [sourceIndexEq, targetIndexEq]
    simp [importCount]
  have finalAt : artifact.artifact.symbolic.functions[finalIndex]? =
      some artifact.exportSymbol.symbolicFunction := by
    simpa [finalSourceIndex] using functionAtLookup
  have finalName : artifact.exportSymbol.symbolicFunction.name = entry := functionName
  have routeExports := route_preserves_exports lowered entries artifact.artifact.symbolic
    routeSuccess
  have lowerTables := Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables
    lowerSuccess
  obtain ⟨source, sourceLowered, _importsEq, exportsEq, _initializersEq,
      _runtimeOperationsEq, functionsEq⟩ := lowerTables
  have lowerExported : entry ∈ source.exports := by
    rw [← exportsEq, ← routeExports]
    exact finalExported
  have sourceFunctionMember : entry ∈ source.functions.map (·.name) :=
    Fir.Compiler.Coverage.lower_success_exports_defined sourceLowered lowerExported
  obtain ⟨someFunction, someFunctionMember, someFunctionName⟩ :=
    Array.mem_map.mp sourceFunctionMember
  have sourceAny : source.functions.any (fun function => function.name == entry) = true :=
    Array.any_eq_true'.mpr ⟨someFunction, someFunctionMember, by simp [someFunctionName]⟩
  have sourceFindIsSome :
      (source.functions.findIdx? (·.name == entry)).isSome = true := by
    simpa [Array.findIdx?_isSome] using sourceAny
  cases sourceFind : source.functions.findIdx? (·.name == entry) with
  | none => simp [sourceFind] at sourceFindIsSome
  | some sourceIndex =>
      obtain ⟨sourceIndexBound, sourceMatches, _sourceEarlier⟩ :=
        Array.findIdx?_eq_some_iff_getElem.mp sourceFind
      have sourceName : source.functions[sourceIndex].name = entry :=
        beq_iff_eq.mp sourceMatches
      have shapeAtSource := routed_index_shape_of_below functionsEq routeSuccess
        sourceIndexBound
      obtain ⟨sourceFunction, routedFunction, sourceAt, routedAt, routedName, _params,
          _results⟩ := shapeAtSource
      obtain ⟨_sourceAtBound, sourceAtValue⟩ := Array.getElem?_eq_some_iff.mp sourceAt
      have sourceFunctionName : sourceFunction.name = entry := by
        rw [← sourceAtValue]
        exact sourceName
      have routedNameEntry : routedFunction.name = entry := routedName.trans sourceFunctionName
      have routedMatches : (routedFunction.name == entry) = true := by
        simp [routedNameEntry]
      obtain ⟨_routedAtBound, routedAtValue⟩ := Array.getElem?_eq_some_iff.mp routedAt
      have indexedRoutedMatches :
          (artifact.artifact.symbolic.functions[sourceIndex].name == entry) = true := by
        simpa [routedAtValue] using routedMatches
      obtain ⟨_finalIndexBound, _finalMatches, finalEarlier⟩ :=
        Array.findIdx?_eq_some_iff_getElem.mp finalFind
      have finalIndexLe : finalIndex ≤ sourceIndex := Nat.le_of_not_gt (by
        intro finalTooLate
        exact finalEarlier sourceIndex finalTooLate indexedRoutedMatches)
      have finalIndexBound : finalIndex < source.functions.size :=
        Nat.lt_of_le_of_lt finalIndexLe sourceIndexBound
      obtain ⟨rawFunction, routedAtFinal, rawAtFinal, routedAtFinalProof, rawNameFinal,
          rawParamsFinal, rawResultsFinal⟩ :=
        routed_index_shape_of_below functionsEq routeSuccess finalIndexBound
      have routedEq : routedAtFinal = artifact.exportSymbol.symbolicFunction :=
        Option.some.inj (routedAtFinalProof.symm.trans finalAt)
      have rawMember : rawFunction ∈ source.functions := by
        obtain ⟨bound, valueEq⟩ := Array.getElem?_eq_some_iff.mp rawAtFinal
        exact Array.mem_iff_getElem.mpr ⟨finalIndex, bound, valueEq⟩
      obtain ⟨named, namedMember, namedEntry, _⟩ :=
        Fir.Compiler.Coverage.lower_success_export_source sourceLowered lowerExported
      obtain ⟨declaration, declarationMember, _, declarationLowered⟩ :=
        Fir.Compiler.Coverage.lower_success_function_of_name sourceLowered rawMember namedMember
          (by rw [namedEntry, ← finalName, ← routedEq]; exact rawNameFinal.symm)
      cases valueEq : declaration.value with
      | extern external =>
          have noFunction := declarationLowered
          simp only [Fir.Wasm.lowerDecl, Fir.Wasm.lowerDeclWithClosureCandidates,
            valueEq, pure, Except.pure, Except.ok.injEq] at noFunction
          cases noFunction
      | code code =>
          have declarationSignature := Fir.Compiler.Coverage.lowerDecl_code_success_signature
            valueEq declarationLowered
          obtain ⟨_params, _results, _paramsAdded, _resultsSelected, declarationName,
              _functionParams, _functionResults⟩ := declarationSignature
          have declarationNameEntry : declaration.name = entry :=
            declarationName.symm.trans (by
              calc
                rawFunction.name = routedAtFinal.name := rawNameFinal.symm
                _ = artifact.exportSymbol.symbolicFunction.name := by rw [routedEq]
                _ = entry := finalName)
          have sourceAbi := sourceEntryAbi_of_lowerDecl_success checked declarationMember
            declarationNameEntry valueEq declarationLowered
          have abiShape : symbolicFunctionAbi rawFunction =
              symbolicFunctionAbi artifact.exportSymbol.symbolicFunction := by
            cases routedEq
            simp [symbolicFunctionAbi, rawParamsFinal.symm, rawResultsFinal.symm]
          have found := findDecl_of_nameUnique_mem
            (Fir.LeanIR.Spec.checkModule_sound checked).typed.names declarationMember
            declarationNameEntry
          refine ⟨⟨finalIndex, artifact.exportSymbol.symbolicFunction,
            finalAt, finalName, finalFind, finalExported, ?_⟩,
            declaration,rawFunction,found,declarationLowered,?_⟩
          · rw [sourceAbi, abiShape]
          intro free
          have rewrittenAt : lowered.functions[finalIndex]? =
              some (Fir.Wasm.Emit.TailCall.rewriteFunction rawFunction).1 := by
            rw [functionsEq, Array.getElem?_map, rawAtFinal]
            rfl
          have uncached :
              (Fir.Wasm.Emit.TailCall.rewriteFunction rawFunction).1.name ∉
                lowered.initializers := by
            rw [(Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape rawFunction).1,
              declarationName, declarationNameEntry, _initializersEq,
              (Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
            exact free
          exact Option.some.inj (finalAt.symm.trans
            (HostedSteps.route_uncached routeSuccess rewrittenAt uncached))

/-- Concrete `TargetModel.abi`: every successful hosted compilation resolves
through Talos's real export lookup to the checked LCNF declaration ABI. -/
theorem hostedBackend_abi
    {module : Fir.LeanIR.Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact hostedBackend module.program entries entry)
    (checked : Fir.LeanIR.Spec.checkModule .bits32 module) :
    HostedAbiMatches artifact.abi module entry := by
  exact hostedAbiMatches_of_loweredEntryAbi artifact.exported
    (hostedCompiled_origin artifact checked).1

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
