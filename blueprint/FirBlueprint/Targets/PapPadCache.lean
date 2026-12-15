import FirBlueprint.Targets.PapResumeFiltered
import FirBlueprint.Targets.PapScanCount

/-! Cache-initializer emptiness, external-import emptiness, and filtered
whole-module lowering assembly for `resumeFilteredProgram`. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation

private theorem collectCachedCallsCode_rcPrefix (names : Array Name)
    (v : FVarId) (steps : List (Bool × Nat)) (k : LCNF.Code .impure) :
    collectCachedCallsCode names (rcPrefix v steps k) = collectCachedCallsCode names k := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨isInc, count⟩
    cases isInc with
    | true =>
      change collectCachedCallsCode names (.inc v count true false (rcPrefix v rest k)) =
        collectCachedCallsCode names k
      rw [collectCachedCallsCode]
      exact ih
    | false =>
      change collectCachedCallsCode names (.dec v count true false none (rcPrefix v rest k)) =
        collectCachedCallsCode names k
      rw [collectCachedCallsCode]
      exact ih

private theorem foldl_cachedCalls_of_return (acc : Array Name)
    (decls : List (LCNF.Decl .impure))
    (hRet : ∀ d ∈ decls, ∃ v, d.value = .code (.return v)) :
    decls.foldl
      (fun names decl =>
        match decl.value with
        | .code code => collectCachedCallsCode names code
        | .extern _ => names)
      acc = acc := by
  induction decls with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨v, hVal⟩ := hRet d List.mem_cons_self
    have hRest : ∀ d' ∈ rest, ∃ v', d'.value = .code (.return v') :=
      fun d' hd' => hRet d' (List.mem_cons_of_mem d hd')
    simp only [List.foldl_cons, hVal, collectCachedCallsCode_return]
    exact ih hRest

/-- Every declaration in `resumeFilteredProgram` has zero nullary `fap` calls,
so the compiler discovers no lazy-cache initializers. -/
theorem cachedDeclarationNames_resumeFilteredProgram
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool)) :
    cachedDeclarationNames (resumeFilteredProgram first steps extras) = #[] := by
  have hEntryCode : (PairProgram.entry steps).value = .code (body steps) := rfl
  have hProjectCode :
      (PairProgram.project first).value = .code (.return (if first then x else y)) := rfl
  have hCapVal : capture.value = .pap `project #[.fvar u] := rfl
  have hAppVal : applyPair.value = .fvar c #[.fvar p] := rfl
  have hEntryCalls : collectCachedCallsCode #[] (body steps) = #[] := by
    simp only [body, collectCachedCallsCode, hCapVal, collectCachedCallsCode_rcPrefix, hAppVal]
  unfold cachedDeclarationNames resumeFilteredProgram
  rw [← Array.foldl_toList, List.toList_toArray]
  rw [List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [hEntryCode, hEntryCalls, hProjectCode, collectCachedCallsCode_return]
  exact foldl_cachedCalls_of_return #[] _ (by
    intro d hd
    rcases List.mem_map.mp hd with ⟨⟨nm, b⟩, _, rfl⟩
    exact ⟨if b then x else y, rfl⟩)

private theorem list_filterMapM_eq_ok_nil_of_none
    (f : LCNF.Decl .impure → Except CompileError (Option Fir.Wasm.Import))
    (decls : List (LCNF.Decl .impure))
    (hNone : ∀ d ∈ decls, f d = pure none) :
    decls.filterMapM f = .ok [] := by
  induction decls with
  | nil =>
    simp only [List.filterMapM_nil, pure, Except.pure]
  | cons d rest ih =>
    have hd : f d = pure none := hNone d List.mem_cons_self
    have hRest : ∀ d' ∈ rest, f d' = pure none :=
      fun d' hd' => hNone d' (List.mem_cons_of_mem d hd')
    rw [List.filterMapM_cons, hd]
    change rest.filterMapM f = .ok []
    exact ih hRest

/-- Any program whose declarations are all `.code` definitions emits no
external imports during `lowerWithClosureTargetFilter`. -/
theorem externalImports_filterMapM_of_all_code
    (prog : ImpureProgram)
    (hCode : ∀ d ∈ prog.decls, ∃ code, d.value = .code code) :
    prog.decls.filterMapM (m := Except CompileError) (fun decl =>
      match decl.value with
      | .extern _ => do
          match externalImport decl with
          | .ok import_ => return some import_
          | .error error => throw (.abi error)
      | .code _ => pure none) = .ok #[] := by
  have hNone :
      ∀ d ∈ prog.decls.toList,
        ((match d.value with
        | .extern _ => do
            match externalImport d with
            | .ok import_ => return some import_
            | .error error => throw (.abi error)
        | .code _ => pure none) : Except CompileError (Option Fir.Wasm.Import)) = pure none := by
    intro d hd
    obtain ⟨code, hVal⟩ := hCode d (Array.mem_toList_iff.mp hd)
    rw [hVal]
  rw [← Array.toArray_toList (xs := prog.decls), List.filterMapM_toArray,
    list_filterMapM_eq_ok_nil_of_none _ prog.decls.toList hNone]
  rfl

/-- Every declaration in `resumeFilteredProgram` is a `.code` declaration, so
the exact external-import traversal in `lowerWithClosureTargetFilter` returns
`.ok #[]`. -/
theorem externalImports_filterMapM_resumeFilteredProgram
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool)) :
    (resumeFilteredProgram first steps extras).decls.filterMapM (m := Except CompileError)
      (fun decl =>
        match decl.value with
        | .extern _ => do
            match externalImport decl with
            | .ok import_ => return some import_
            | .error error => throw (.abi error)
        | .code _ => pure none) = .ok #[] := by
  apply externalImports_filterMapM_of_all_code
  intro d hMem
  rw [← Array.mem_toList_iff] at hMem
  simp only [resumeFilteredProgram, List.toList_toArray, List.mem_cons,
    List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | ⟨⟨nm, b⟩, _, rfl⟩ | rfl
  · exact ⟨body steps, rfl⟩
  · exact ⟨.return (if b then x else y), rfl⟩
  · exact ⟨.return (if first then x else y), rfl⟩

/-- Assemble filtered supported lowering for `resumeFilteredProgram` from
validation, declaration lowering, and runtime-operation agreement with
`pairModule q`, for an arbitrary lowered function array `fs`. -/
theorem lowerSupportedWithClosureTargets_resumeFilteredProgram_of_functions
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (fs : Array Fir.Wasm.Function) :
    let prog := resumeFilteredProgram q.first q.steps extras
    let sym := { pairModule q with functions := fs, exports := fs.map (·.name) }
    validateSupported prog = .ok () →
    prog.decls.filterMapM
      (lowerDeclWithClosureCandidates prog #[] (some (candidates prog))) = .ok fs →
    collectRuntimeOps fs = (pairModule q).runtimeOperations →
    lowerSupportedWithClosureTargets prog (targets prog) = .ok sym := by
  intro prog sym hValid hDecls hOps
  have hCached : cachedDeclarationNames prog = #[] :=
    cachedDeclarationNames_resumeFilteredProgram q.first q.steps extras
  have hCand :
      (prog.decls.filter fun target => (targets prog).contains target.name) =
        candidates prog := rfl
  have hExt :
      prog.decls.filterMapM (m := Except CompileError) (fun decl =>
        match decl.value with
        | .extern _ => do
            match externalImport decl with
            | .ok import_ => return some import_
            | .error error => throw (.abi error)
        | .code _ => pure none) = .ok #[] :=
    externalImports_filterMapM_resumeFilteredProgram q.first q.steps extras
  have hAbi : (pairModule q).runtimeOperations.all RuntimeOp.abiWellFormed = true :=
    pairModule_runtimeOperations_abiWellFormed q
  rw [lowerSupportedWithClosureTargets, hValid]
  simp only [lowerWithClosureTargets, lowerWithClosureTargetFilter, hCached,
    Option.map_some, hCand, hDecls, Bind.bind, Except.bind, hOps, hAbi, ↓reduceIte]
  erw [hExt]
  simp only [Array.append_empty, pure, Except.pure]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
