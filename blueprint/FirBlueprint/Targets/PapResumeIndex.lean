import FirBlueprint.Targets.ExceptBind
import FirTalos.ConcreteFinalLcnfTyping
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

/-- Locate the symbolic function selected by the adapter, before
mapping the internal functions or subtracting the host import count. -/
theorem symbolicIndex {sm : Fir.Wasm.Module} {name : Name} {ix : Nat}
    (target : FirTalos.findFunctionTarget? sm name = some ix) :
    sm.imports.size ≤ ix ∧
      ∃ sf, sm.functions[ix - sm.imports.size]? = some sf ∧ sf.name = name := by
  unfold FirTalos.findFunctionTarget? at target
  cases idxEq : sm.functions.findIdx? (·.name == name) with
  | none => simp [idxEq] at target
  | some idx =>
    simp only [idxEq, Option.map_some, Option.some.injEq] at target
    obtain ⟨bound, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp idxEq
    rw [← target]
    exact ⟨by omega, sm.functions[idx], by simp, beq_iff_eq.mp same⟩

/-- A successful function lookup identifies an actual adapted definition,
with its exact symbolic origin and numeric index, independently of imports
of the same name. -/
theorem adapted_internal_function
    {sm : Fir.Wasm.Module} {target : AdaptedModule} {ix : Nat} {name : Name}
    (adapted : FirTalos.adapt sm = .ok target)
    (functionTarget : FirTalos.findFunctionTarget? sm name = some ix) :
    target.wasmModule.imports.length ≤ ix ∧
      ∃ sf ∈ sm.functions, sf.name = name ∧
        ∃ fn, FirTalos.function sm sf = .ok fn ∧
          target.wasmModule.funcs[ix - target.wasmModule.imports.length]? = some fn := by
  obtain ⟨bound, sf, hit, same⟩ := symbolicIndex functionTarget
  have pick : sm.functions.toList[ix - sm.imports.size]? = some sf := by simpa using hit
  obtain ⟨_, functions, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  obtain ⟨fn, row, found⟩ := exceptListMapM_getElem?_eq_some functions pick
  rw [FirTalos.Correctness.adapt_preserves_import_count adapted, layout]
  exact ⟨bound, sf, Array.mem_of_getElem? hit, same, fn, row, found⟩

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
  obtain ⟨bound, sf, mem, name, fn, row, found⟩ := adapted_internal_function adapted functionTarget
  obtain ⟨n, one⟩ := rowShape sf mem name
  have sig := function_preserves_signature row
  exact ⟨bound, fn, found, by simp [Wasm.Function.numParams, sig.1, n], by simp [sig.2.2, one]⟩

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

private theorem projection_locals {p : Fir.LeanIR.ImpureProgram} {id : FVarId} {raw locals : LocalKinds}
    (rawEq : collectLocals [] (.return id) = .ok raw)
    (localEq : refineNamedCallLocalKinds p raw (.return id) = .ok locals) :
    locals = [] := by
  unfold collectLocals at rawEq
  rw [collectLocalKindInsertions.eq_def] at rawEq
  have rawNil : raw = [] := Except.ok.inj rawEq.symm
  subst raw
  unfold refineNamedCallLocalKinds at localEq
  rw [collectEffectiveLocalKindUpdates.eq_def] at localEq
  exact Except.ok.inj localEq.symm

private theorem lowerDecl_origin
    {program : Fir.LeanIR.ImpureProgram}
    {cachedDeclarations : Array Name}
    {closureCandidates? : Option (Array (LCNF.Decl .impure))}
    {declaration : LCNF.Decl .impure}
    {sf : Fir.Wasm.Function}
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program cachedDeclarations
      closureCandidates? declaration = .ok (some sf)) :
    sf.name = declaration.name ∧
      (∃ ps, addDeclarationParams program declaration = .ok ps ∧ sf.params.toList = ps.reverse) ∧
      (∀ body, declaration.value = .code body →
        compileCode { program, cachedDeclarations, closureCandidates?, localKinds :=
          functionBindings sf } body = .ok sf.body ∧
        ∃ raw locals, collectLocals [] body = .ok raw ∧
          refineNamedCallLocalKinds program raw body = .ok locals ∧
          sf.locals.toList = locals.reverse) ∧
      (∀ k, effectiveDeclarationResultKind? declaration = some k → sf.results = #[k]) := by
  unfold Fir.Wasm.lowerDeclWithClosureCandidates at lowered
  cases valueEq : declaration.value with
  | extern _ =>
      simp [valueEq, pure, Except.pure] at lowered
  | code code =>
      simp only [valueEq] at lowered
      obtain ⟨params, paramsEq, lowered⟩ := exceptBindOk lowered
      obtain ⟨raw, localsEq, lowered⟩ := exceptBindOk lowered
      obtain ⟨locals, refinedEq, lowered⟩ := exceptBindOk lowered
      obtain ⟨body, bodyEq, lowered⟩ := exceptBindOk lowered
      have out : ∃ results, sf = Fir.Wasm.Function.mk declaration.name
          params.reverse.toArray results locals.reverse.toArray body ∧
          ∀ k, effectiveDeclarationResultKind? declaration = some k → results = #[k] := by
        split at lowered
        · simp only [pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at lowered
          exact ⟨_, Option.some.inj lowered.symm, fun _ eq => by grind⟩
        · split at lowered
          · simp only [pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at lowered
            exact ⟨_, Option.some.inj lowered.symm, fun _ eq => by grind⟩
          · contradiction
      obtain ⟨_, result, eff⟩ := out
      subst sf
      refine ⟨rfl, ⟨_, paramsEq, by simp⟩, ?_, eff⟩
      intro code' eq
      cases eq
      refine ⟨?_, ?_⟩
      · simpa only [functionBindings, List.toList_toArray] using bodyEq
      exact ⟨_, _, localsEq, refinedEq, by simp⟩

/-- Reconstruct the canonical context from the lowering inputs and
the parameter and local rows of the symbolic function. -/
def loweredContext (program : Fir.LeanIR.ImpureProgram) (filter : Option (Array Name))
    (sf : Fir.Wasm.Function) : Fir.Wasm.Context :=
  { program, cachedDeclarations := Fir.Wasm.cachedDeclarationNames program
    localKinds := functionBindings sf
    closureCandidates? := filter.map fun names =>
      program.decls.filter fun target => names.contains target.name }

/-- Recover the compilation of a member by its source name, including
the body. No assumption on selection of the closure target is needed. -/
private theorem lowered_rows
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {filter : Option (Array Name)} {sm : Fir.Wasm.Module} {name : Name}
    {sf : Fir.Wasm.Function}
    (unique : program.NamesUnique)
    (source : program.findDecl? name = some d)
    (lowered : lowerWithClosureTargetFilter program filter = .ok sm)
    (mem : sf ∈ sm.functions) (same : sf.name = d.name) :
    (∃ ps, addDeclarationParams program d = .ok ps ∧ sf.params.toList = ps.reverse) ∧
    (∀ body, d.value = .code body →
      compileCode (loweredContext program filter sf) body = .ok sf.body ∧
        ∃ raw locals, collectLocals [] body = .ok raw ∧
          refineNamedCallLocalKinds program raw body = .ok locals ∧
          sf.locals.toList = locals.reverse) ∧
    (∀ k, effectiveDeclarationResultKind? d = some k → sf.results = #[k]) := by
  obtain ⟨functionsEq, _⟩ := lowerWithClosureTargetFilter_parts lowered
  have functionsList :
      program.decls.toList.filterMapM
          (Fir.Wasm.lowerDeclWithClosureCandidates program
            (Fir.Wasm.cachedDeclarationNames program)
            (filter.map fun names =>
              program.decls.filter fun target => names.contains target.name)) =
        .ok sm.functions.toList := by
    rw [← Array.toList_filterMapM, functionsEq]
    rfl
  have targetMember : d ∈ program.decls.toList := by
    obtain ⟨_, index, inBounds, selected, _⟩ :=
      Array.find?_eq_some_iff_getElem.mp source
    have member : d ∈ program.decls := by
      rw [← selected]
      exact Array.getElem_mem inBounds
    simpa using member
  obtain ⟨decl, member, origin⟩ :=
    exceptListFilterMapM_source_of_mem functionsList (show sf ∈ sm.functions.toList by simpa using mem)
  obtain ⟨declName, ⟨ps, add, bindings⟩, body, out⟩ := lowerDecl_origin origin
  have eq := declaration_eq_of_namesUnique unique member targetMember (declName.symm.trans same)
  subst decl
  exact ⟨⟨ps, add, bindings⟩, body, out⟩

/-- The compiled body, parameter row and result type belong to the source
declaration. For a direct return there are no local slots. -/
theorem lowered_member
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {filter : Option (Array Name)} {sm : Fir.Wasm.Module} {name : Name}
    {sf : Fir.Wasm.Function}
    (unique : program.NamesUnique)
    (source : program.findDecl? name = some d)
    (lowered : lowerWithClosureTargetFilter program filter = .ok sm)
    (mem : sf ∈ sm.functions) (same : sf.name = d.name) :
    (∃ ps, addDeclarationParams program d = .ok ps ∧ sf.params.toList = ps.reverse) ∧
    (∀ body, d.value = .code body →
      compileCode (loweredContext program filter sf) body = .ok sf.body ∧
        ∀ id, body = .return id → sf.locals = #[]) ∧
    (∀ k, effectiveDeclarationResultKind? d = some k → sf.results = #[k]) := by
  obtain ⟨params, code, out⟩ := lowered_rows unique source lowered mem same
  refine ⟨params, fun k body => ?_, out⟩
  obtain ⟨compiled, raw, locals, get, update, eq⟩ := code k body
  refine ⟨compiled, ?_⟩
  rintro id rfl
  simpa [projection_locals get update] using eq

/-- Recover both halves of the adapter's local layout from the source declaration,
including refinements made for internal named calls. -/
theorem lowered_layout
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {filter : Option (Array Name)} {sm : Fir.Wasm.Module} {name : Name}
    {sf : Fir.Wasm.Function}
    (unique : program.NamesUnique)
    (source : program.findDecl? name = some d)
    (lowered : lowerWithClosureTargetFilter program filter = .ok sm)
    (mem : sf ∈ sm.functions) (same : sf.name = d.name)
    {code : LCNF.Code .impure} (body : d.value = .code code)
    (param : LocalKinds) (localRow : LocalKinds)
    (params : addDeclarationParams program d = .ok param.reverse)
    (collect : (do
        let raw ← collectLocals [] code
        refineNamedCallLocalKinds program raw code) = .ok localRow.reverse) :
    sf.params.toList = param ∧ sf.locals.toList = localRow := by
  obtain ⟨⟨_, add, names⟩, origin, _⟩ := lowered_rows unique source lowered mem same
  obtain ⟨_, _, _, get, update, row⟩ := origin _ body
  rw [get] at collect
  rw [← Except.ok.inj (params.symm.trans add)] at names
  rw [← Except.ok.inj (collect.symm.trans update)] at row
  simpa using And.intro names row

/-- The function at the same index in the two modules adapts the actual
compiled body. Keep the terminal suffix the adapter chose. -/
theorem adapted_body {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {filter : Option (Array Name)} {sm : Fir.Wasm.Module} {name : Name}
    {m : AdaptedModule} {sf : Fir.Wasm.Function} {f : Wasm.Function} {i : Nat}
    {code : LCNF.Code .impure}
    (unique : program.NamesUnique) (source : program.findDecl? name = some d)
    (body : d.value = .code code)
    (lowered : lowerWithClosureTargetFilter program filter = .ok sm)
    (adapted : FirTalos.adapt sm = .ok m)
    (selected : sm.functions[i]? = some sf) (same : sf.name = d.name)
    (entry : m.wasmModule.funcs[i]? = some f) :
    ∃ target, CodeAdapted (loweredContext program filter sf) sm sf [] code target ∧
      f.body = target ++ functionTerminal sm sf := by
  obtain ⟨_, origin, _⟩ :=
    lowered_member unique source lowered (Array.mem_of_getElem? selected) same
  obtain ⟨_, run, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  have pick : sm.functions.toList[i]? = some sf := by simpa using selected
  obtain ⟨_, fn, found⟩ := exceptListMapM_getElem?_eq_some run pick
  rw [layout] at entry
  cases Option.some.inj (found.symm.trans entry)
  obtain ⟨_, numeric, eq⟩ := function_preserves_body fn
  exact ⟨_, ⟨_, (origin _ body).1, numeric⟩, eq⟩

private theorem parameter_bindings
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {ps : LocalKinds}
    (distinct : (d.params.toList.map (·.fvarId.name)).Nodup)
    (known : declarationParameterKinds? program d = some ks)
    (add : addDeclarationParams program d = .ok ps) :
    ps.reverse = (d.params.toList.zip ks.toList).map fun p => (p.1.fvarId, p.2) := by
  unfold declarationParameterKinds? at known
  rw [Array.mapM_eq_mapM_toList] at known
  cases eq : d.params.toList.mapM (declarationParamKind? program d) with
  | none => simp [eq] at known
  | some kinds =>
    have same : ks = kinds.toArray := by simpa [eq] using known.symm
    have fold := declarationParamFold_exact (locals := []) distinct (by simp) eq
    change d.params.foldlM (declarationParamStep program d) [] = .ok ps at add
    rw [← Array.foldlM_toList, fold] at add
    simp [same, ← Except.ok.inj add]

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

/-- Recover exact parameter bindings, optional result facts and the internal
function in either lowering from its source row and function lookup.
This requires no full closure-call resolution or imported call index. -/
theorem lowered_internal_function
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {filter : Option (Array Name)}
    {sm : Fir.Wasm.Module} {target : AdaptedModule} {ix : Nat} {name : Name}
    (unique : program.NamesUnique)
    (source : program.findDecl? name = some d)
    (distinct : (d.params.toList.map (·.fvarId.name)).Nodup)
    (known : declarationParameterKinds? program d = some ks)
    (lowered : lowerWithClosureTargetFilter program filter = .ok sm)
    (adapted : FirTalos.adapt sm = .ok target)
    (index : FirTalos.findFunctionTarget? sm d.name = some ix) :
    target.wasmModule.imports.length ≤ ix ∧
      ∃ sf ∈ sm.functions, sf.name = d.name ∧
        sf.params.toList = (d.params.toList.zip ks.toList).map (fun p => (p.1.fvarId, p.2)) ∧
        ∃ fn, FirTalos.function sm sf = .ok fn ∧
          target.wasmModule.funcs[ix - target.wasmModule.imports.length]? = some fn ∧
          fn.numParams = ks.size ∧
          (∀ k, effectiveDeclarationResultKind? d = some k →
            sf.results = #[k] ∧ fn.results.length = 1) := by
  obtain ⟨bound, sf, mem, same, fn, row, found⟩ := adapted_internal_function adapted index
  obtain ⟨⟨ps, add, bindings⟩, _, out⟩ := lowered_member unique source lowered mem same
  have params := bindings.trans (parameter_bindings distinct known add)
  have arity := congrArg List.length params
  have size := declarationParameterKinds?_size_of_some known
  simp [size] at arity
  have sig := function_preserves_signature row
  refine ⟨bound, sf, mem, same, params, fn, row, found,
    by simp [Wasm.Function.numParams, sig.1, arity, size], ?_⟩
  exact fun k output => ⟨out k output, by simp [sig.2.2, out k output]⟩

/-- An internal source declaration has no competing import in either
lowering. Its direct call therefore resolves to the adapted definition. -/
theorem internal_call_index
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {body : LCNF.Code .impure} {filter : Option (Array Name)}
    {sm : Fir.Wasm.Module} {ix : Nat} {name : Name}
    (unique : program.NamesUnique)
    (lowered : lowerWithClosureTargetFilter program filter = .ok sm)
    (source : program.findDecl? name = some d)
    (internal : d.value = .code body)
    (call : callIndex? sm (.declaration name) = some ix) :
    findFunctionTarget? sm d.name = some ix := by
  have noImport := findImportTarget?_eq_none_of_lowerWithClosureTargetFilter unique lowered source internal
  have same : d.name = name := beq_iff_eq.mp
    (Array.find?_some (p := fun a : LCNF.Decl .impure => a.name == name) source)
  change (findImportTarget? sm (.declaration name) <|> findFunctionTarget? sm name) = some ix at call
  rw [noImport, ← same] at call
  exact call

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
  have index := internal_call_index namesUnique lowered r.targetFound r.bodyEq callFound
  obtain ⟨bound, _, _, _, _, fn, _, found, arity, results⟩ :=
    lowered_internal_function namesUnique r.targetFound (declarationParameterNamesNodup paramUnique)
      r.parametersKnown lowered adapted index
  have one := (results _ r.targetResult).2
  exact ⟨bound, fn, found, arity, one⟩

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
