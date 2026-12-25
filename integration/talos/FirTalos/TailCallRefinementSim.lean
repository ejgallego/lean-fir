import FirTalos.TailCallRefinementExec

/-!
# Wasm-to-Wasm Tail-Call Simulation Relation and Lock-Step Diagram

This module defines the Wasm-to-Wasm simulation relation `SimState` connecting
structured execution of an adapted module `pre` (before `eliminateDirectSelfCalls`)
and `post` (after `eliminateDirectSelfCalls`), and proves the 3-way step diagram
`SimState.step`:

1. Both terminate with the exact same non-trap `Behavior`.
2. Both trap with the exact same `trapStore`.
3. Both advance via `SimAdvance` (`≥ 1` steps on BOTH sides, preserving stores
   across all administrative/restart/unwinding intermediate steps) to a new
   `SimState`-related pair.
-/

open private
  sameFVar
  from Fir.Wasm.Emit.TailCall

private abbrev tcSameFVar := sameFVar
private theorem tcSameFVar_def (a b : Lean.FVarId) : tcSameFVar a b = (a.name == b.name) := rfl

namespace FirTalos.TailCallRefinement

open Lean
open Fir.Wasm
open Fir.Wasm.Emit.TailCall
open Fir.Compiler
open FirTalos.Correctness
open FirTalos.GenericTargetMachine

open private
  FVarNames
  functionLocalNames
  containsFVar
  insertFVar
  intersectFVars
  isFunctionLocal
  AssignmentFlow
  AssignmentFlow.mk
  AssignmentFlow.fallthrough
  AssignmentFlow.branches
  AssignmentFlow.needsInitialization
  mergeAssigned
  analyzeInstructions
  analyzeInstruction
  localsNeedingInitialization
  functionBodyFallsThrough
  restartInstructions
  containsLabel
  labels_bound
  freshLoopLabel
  freshLoopLabel_not_contains
  rewriteInstructions
  rewriteInstruction
  containsDirectSelfTailCall
  functionBodyFallsThrough_of_checked
  tailArguments
  retHeight
  roundTripHeight
  freshBlock_body
  freshLoop_body
  freshIfElse_bodies
  from Fir.Wasm.Emit.TailCall

open private
  insertDeclarationCall
  validator_bind_ok
  validateModuleShapeWithIndex
  putLocal
  putLocal_away
  checkUnaryPhysical
  checkBinaryPhysical
  checkLoadPhysical
  checkStorePhysical
  from Fir.Wasm.Validate

/-! ### Connecting `m.checkIndex` to `m.callSignature?`, `callIndex?`, and `functionTerminal` -/

private local instance instLawfulBEqAbiKind : LawfulBEq AbiKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> rfl

private local instance instLawfulBEqLitValue : LawfulBEq Compiler.LCNF.LitValue where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;>
      first | contradiction | (
        change Compiler.LCNF.instBEqLitValue.beq _ _ = true at h
        simp [Compiler.LCNF.instBEqLitValue.beq] at h
        rw [h])
  rfl {a} := by
    cases a <;> (
      change Compiler.LCNF.instBEqLitValue.beq _ _ = true
      simp [Compiler.LCNF.instBEqLitValue.beq])

private local instance instLawfulBEqCtorInfo : LawfulBEq Compiler.LCNF.CtorInfo where
  eq_of_beq {a b} h := by
    cases a; cases b
    change Compiler.LCNF.instBEqCtorInfo.beq _ _ = true at h
    simp [Compiler.LCNF.instBEqCtorInfo.beq] at h
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    subst h1 h2 h3 h4 h5; rfl
  rfl {a} := by
    cases a
    change Compiler.LCNF.instBEqCtorInfo.beq _ _ = true
    simp [Compiler.LCNF.instBEqCtorInfo.beq]

private local instance instLawfulBEqRuntimeOp : LawfulBEq RuntimeOp where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | contradiction | rfl | (
      change instBEqRuntimeOp.beq _ _ = true at h
      simp [instBEqRuntimeOp.beq, RuntimeOp.ctorIdx] at h
      try subst h
      try (rcases h with ⟨h1, h2⟩; subst h1; try subst h2)
      try (rcases h2 with ⟨h2, h3⟩; subst h2; try subst h3)
      try (rcases h3 with ⟨h3, h4⟩; subst h3; try subst h4)
      try (rcases h4 with ⟨h4, h5⟩; subst h4; subst h5)
      rfl)
  rfl {a} := by
    cases a <;> (
      change instBEqRuntimeOp.beq _ _ = true
      simp [instBEqRuntimeOp.beq, RuntimeOp.ctorIdx])

private local instance instLawfulHashableRuntimeOp : LawfulHashable RuntimeOp where
  hash_eq _ _ h := by rw [eq_of_beq h]

private local instance instLawfulBEqImportKey : LawfulBEq ImportKey where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | contradiction | (
      change instBEqImportKey.beq _ _ = true at h
      simp [instBEqImportKey.beq] at h
      rw [h])
  rfl {a} := by
    cases a <;> (
      change instBEqImportKey.beq _ _ = true
      simp [instBEqImportKey.beq])

private local instance instLawfulBEqSignature : LawfulBEq Signature where
  eq_of_beq {a b} h := by
    cases a; cases b
    change instBEqSignature.beq _ _ = true at h
    simp [instBEqSignature.beq] at h
    rcases h with ⟨h1, h2⟩
    rw [h1, h2]
  rfl {a} := by
    cases a
    change instBEqSignature.beq _ _ = true
    simp [instBEqSignature.beq]

private theorem checkIndex_runtime_contains (imports : List Fir.Wasm.Import)
    (acc : Std.HashSet RuntimeOp) (op : RuntimeOp) :
    (imports.foldl (fun calls imp =>
      match imp.operation? with | some o => calls.insert o | none => calls) acc).contains op = true ↔
      acc.contains op = true ∨ imports.any (·.key == .runtime op) = true := by
  induction imports generalizing acc with
  | nil => simp
  | cons imp rest ih =>
    rw [List.foldl_cons, ih, List.any_cons, Bool.or_eq_true]
    cases hKey : imp.key with
    | runtime r =>
      have hOp : imp.operation? = some r := by simp [Fir.Wasm.Import.operation?, hKey]
      simp only [hOp, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
        Fir.Wasm.ImportKey.runtime.injEq]
      tauto
    | external name =>
      have hOp : imp.operation? = none := by simp [Fir.Wasm.Import.operation?, hKey]
      simp only [hOp]
      have hNe : (Fir.Wasm.ImportKey.external name == Fir.Wasm.ImportKey.runtime op) = false := rfl
      simp [hNe]

private theorem insertDeclarationCall_get?_of_some (t : Std.HashMap Name Signature)
    (k : Name) (s : Signature) {n : Name} {v : Signature}
    (h : t.get? n = some v) :
    (insertDeclarationCall t k s).get? n = some v := by
  unfold insertDeclarationCall
  split
  · exact h
  · rename_i hNot
    have hNe : k ≠ n := by
      intro hEq; subst hEq
      have hElem : t[k]? = some v := by rwa [← Std.HashMap.get?_eq_getElem?]
      have hCont : t.contains k = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, hElem]; rfl
      exact hNot hCont
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hNe]
    simpa [← Std.HashMap.get?_eq_getElem?] using h

private theorem foldl_imports_decl_get? (imports : List Fir.Wasm.Import)
    (acc : Std.HashMap Name Signature) (name : Name) :
    (imports.foldl (fun calls imp =>
      match imp.declaration? with
      | some n => insertDeclarationCall calls n imp.signature
      | none => calls) acc).get? name =
      match acc.get? name with
      | some s => some s
      | none => (imports.find? (·.declaration? == some name)).map (·.signature) := by
  induction imports generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.find?_nil, Option.map_none]
    cases acc.get? name <;> rfl
  | cons imp rest ih =>
    rw [List.foldl_cons, ih, List.find?_cons]
    cases hAcc : acc.get? name with
    | some s =>
      have hKeep : (match imp.declaration? with
          | some n => insertDeclarationCall acc n imp.signature
          | none => acc).get? name = some s := by
        cases imp.declaration? with
        | none => exact hAcc
        | some n => exact insertDeclarationCall_get?_of_some acc n imp.signature hAcc
      rw [hKeep]
    | none =>
      cases hDecl : imp.declaration? with
      | none =>
        have hF : (none == some name) = false := rfl
        simp only [hF, hAcc]
      | some n =>
        by_cases hEq : n = name
        · subst hEq
          have hElem : acc[n]? = none := by rwa [← Std.HashMap.get?_eq_getElem?]
          have hNotCont : acc.contains n = false := by
            rw [Std.HashMap.contains_eq_isSome_getElem?, hElem]; rfl
          have hIns : (insertDeclarationCall acc n imp.signature).get? n = some imp.signature := by
            simp only [insertDeclarationCall, hNotCont, Bool.false_eq_true, ↓reduceIte,
              Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_self_eq_true]
          rw [hIns]
          simp
        · have hNeB : (some n == some name) = false := by simp [hEq]
          have hIns : (insertDeclarationCall acc n imp.signature).get? name = none := by
            unfold insertDeclarationCall
            split
            · exact hAcc
            · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
                beq_eq_false_iff_ne.mpr hEq]
              simpa [← Std.HashMap.get?_eq_getElem?] using hAcc
          rw [hIns]
          simp [hNeB]

private theorem foldl_funcs_decl_get? (funcs : List Fir.Wasm.Function)
    (acc : Std.HashMap Name Signature) (name : Name) :
    (funcs.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature) acc).get? name =
      match acc.get? name with
      | some s => some s
      | none => (funcs.find? (·.name == name)).map Function.signature := by
  induction funcs generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.find?_nil, Option.map_none]
    cases acc.get? name <;> rfl
  | cons fn rest ih =>
    rw [List.foldl_cons, ih, List.find?_cons]
    cases hAcc : acc.get? name with
    | some s =>
      rw [insertDeclarationCall_get?_of_some acc fn.name fn.signature hAcc]
    | none =>
      by_cases hEq : fn.name = name
      · subst hEq
        have hElem : acc[fn.name]? = none := by rwa [← Std.HashMap.get?_eq_getElem?]
        have hNotCont : acc.contains fn.name = false := by
          rw [Std.HashMap.contains_eq_isSome_getElem?, hElem]; rfl
        have hIns : (insertDeclarationCall acc fn.name fn.signature).get? fn.name = some fn.signature := by
          simp only [insertDeclarationCall, hNotCont, Bool.false_eq_true, ↓reduceIte,
            Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_self_eq_true]
        rw [hIns]
        simp
      · have hNeB : (fn.name == name) = false := by simp [hEq]
        have hIns : (insertDeclarationCall acc fn.name fn.signature).get? name = none := by
          unfold insertDeclarationCall
          split
          · exact hAcc
          · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
              beq_eq_false_iff_ne.mpr hEq]
            simpa [← Std.HashMap.get?_eq_getElem?] using hAcc
        rw [hIns]
        simp [hNeB]

/-- `m.checkIndex.callSignature?` agrees with `m.callSignature?` on every target. -/
theorem checkIndex_callSignature?_eq (m : Fir.Wasm.Module) (target : CallTarget) :
    m.checkIndex.callSignature? target = m.callSignature? target := by
  cases target with
  | runtime op =>
    simp only [CheckIndex.callSignature?, Module.checkIndex, Module.callSignature?]
    have hFoldEq :
        m.imports.foldl (fun calls imp =>
          match imp.operation? with | some o => calls.insert o | none => calls)
          (Std.HashSet.emptyWithCapacity m.runtimeOperations.size) =
        m.imports.toList.foldl (fun calls imp =>
          match imp.operation? with | some o => calls.insert o | none => calls)
          (Std.HashSet.emptyWithCapacity m.runtimeOperations.size) :=
      (Array.foldl_toList ..).symm
    have hIff := checkIndex_runtime_contains m.imports.toList
      (Std.HashSet.emptyWithCapacity m.runtimeOperations.size) op
    have hEmptyF : (Std.HashSet.emptyWithCapacity m.runtimeOperations.size :
        Std.HashSet RuntimeOp).contains op = false := by
      simp [Std.HashSet.contains_emptyWithCapacity]
    rw [hEmptyF] at hIff
    simp only [Bool.false_eq_true, false_or] at hIff
    have hAnyEq : m.imports.toList.any (·.key == .runtime op) =
        m.imports.any (·.key == .runtime op) := by
      simp
    rw [hAnyEq] at hIff
    have hBoolEq :
        (m.imports.foldl (fun calls imp =>
          match imp.operation? with | some o => calls.insert o | none => calls)
          (Std.HashSet.emptyWithCapacity m.runtimeOperations.size)).contains op =
        m.imports.any (·.key == .runtime op) := by
      rw [hFoldEq]
      exact Bool.eq_iff_iff.mpr hIff
    exact congrArg (fun b => if b = true then some op.signature else none) hBoolEq
  | declaration name =>
    simp only [CheckIndex.callSignature?, Module.checkIndex, Module.callSignature?]
    have hFnEq :
        (m.functions.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature)
          (m.imports.foldl (fun calls imp =>
            match imp.declaration? with
            | some n => insertDeclarationCall calls n imp.signature
            | none => calls)
            (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size)))).get? name =
        (m.functions.toList.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature)
          (m.imports.toList.foldl (fun calls imp =>
            match imp.declaration? with
            | some n => insertDeclarationCall calls n imp.signature
            | none => calls)
            (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size)))).get? name := by
      rw [Array.foldl_toList, Array.foldl_toList]
    refine hFnEq.trans ?_
    rw [foldl_funcs_decl_get?, foldl_imports_decl_get?]
    have hEmpty : (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size) :
        Std.HashMap Name Signature).get? name = none := by
      rw [Std.HashMap.get?_eq_getElem?]; simp
    rw [hEmpty]
    dsimp only
    rw [Array.find?_toList, Array.find?_toList]
    cases m.imports.find? (·.declaration? == some name) <;> rfl

private theorem findLocalKind?_of_nodup (xs : LocalKinds)
    (hNodup : (xs.map (·.1.name)).Nodup) (x : FVarId) :
    (xs.foldl putLocal (Std.HashMap.emptyWithCapacity xs.length)).get? x.name =
      findLocalKind? xs x := by
  have hGo : ∀ (ys : LocalKinds) (acc : Std.HashMap Name AbiKind),
      (ys.map (·.1.name)).Nodup →
      (∀ n, n ∈ ys.map (·.1.name) → acc.get? n = none) →
      (ys.foldl putLocal acc).get? x.name =
        match findLocalKind? ys x with
        | some k => some k
        | none => acc.get? x.name := by
    intro ys acc hNd hFresh
    induction ys generalizing acc with
    | nil =>
      simp only [List.foldl_nil, findLocalKind?]
    | cons entry rest ih =>
      rcases entry with ⟨y, k⟩
      simp only [List.map_cons, List.nodup_cons] at hNd
      rw [List.foldl_cons]
      have hRestFresh : ∀ n, n ∈ rest.map (·.1.name) → (putLocal acc (y, k)).get? n = none := by
        intro n hn
        have hNe : y.name ≠ n := fun hEq => hNd.1 (hEq ▸ hn)
        unfold putLocal
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hNe]
        simpa [← Std.HashMap.get?_eq_getElem?] using hFresh n (List.mem_cons_of_mem _ hn)
      rw [ih (putLocal acc (y, k)) hNd.2 hRestFresh]
      simp only [findLocalKind?]
      by_cases hEq : y.name = x.name
      · have hNotRest : x.name ∉ rest.map (·.1.name) := hEq ▸ hNd.1
        have hRestNone : findLocalKind? rest x = none := by
          clear ih hRestFresh hFresh hNd
          induction rest with
          | nil => rfl
          | cons e r ihr =>
            simp only [List.map_cons, List.mem_cons, not_or] at hNotRest
            simp [findLocalKind?, beq_eq_false_iff_ne.mpr (Ne.symm hNotRest.1), ihr hNotRest.2]
        rw [hRestNone]
        simp only [hEq, beq_self_eq_true, ↓reduceIte, putLocal,
          Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      · have hNeB : (y.name == x.name) = false := beq_eq_false_iff_ne.mpr hEq
        simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
        cases findLocalKind? rest x with
        | some k' => rfl
        | none =>
          unfold putLocal
          rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
            beq_eq_false_iff_ne.mpr hEq]
          simp [← Std.HashMap.get?_eq_getElem?]
  have h := hGo xs (Std.HashMap.emptyWithCapacity xs.length) hNodup (fun n _ => by
    rw [Std.HashMap.get?_eq_getElem?]; simp)
  have hEmpty : (Std.HashMap.emptyWithCapacity xs.length : Std.HashMap Name AbiKind).get? x.name = none := by
    rw [Std.HashMap.get?_eq_getElem?]; simp
  rw [hEmpty] at h
  cases hf : findLocalKind? xs x <;> simpa [hf] using h

mutual

private theorem checkInstruction_unindexed_eq_indexed
    (m : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (hNodup : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup)
    (labels : List LabelTarget) (stack? : Option OperandStack)
    (op : Fir.Wasm.Instruction) :
    checkInstruction { module := m, function := f, locals := (f.params ++ f.locals).toList, labels }
      stack? op =
    checkInstruction { validationContext m.checkIndex m f with labels } stack? op := by
  have hLocEq : ∀ x,
      CheckContext.localKind? { validationContext m.checkIndex m f with labels } x =
        findLocalKind? (f.params ++ f.locals).toList x := by
    intro x
    change ((f.params ++ f.locals).foldl (fun t p => t.insert p.1.name p.2)
      (Std.HashMap.emptyWithCapacity (f.params ++ f.locals).size)).get? x.name = _
    rw [← Array.foldl_toList]
    have hSize : (f.params ++ f.locals).size = (f.params ++ f.locals).toList.length := rfl
    rw [hSize]
    exact findLocalKind?_of_nodup (f.params ++ f.locals).toList hNodup x
  cases op with
  | block label body =>
    simp only [checkInstruction, validationContext,
      checkInstructions_unindexed_eq_indexed m f hNodup
        ({ fvarId := label, stack? } :: labels) stack? body]
  | loop label body =>
    simp only [checkInstruction, validationContext,
      checkInstructions_unindexed_eq_indexed m f hNodup
        ({ fvarId := label, stack? } :: labels) stack? body]
  | ifElse thenBody elseBody =>
    simp only [checkInstruction, validationContext]
    congr 1
    funext branchInput
    have hT := checkInstructions_unindexed_eq_indexed m f hNodup labels branchInput thenBody
    have hE := checkInstructions_unindexed_eq_indexed m f hNodup labels branchInput elseBody
    simp only [validationContext] at hT hE
    rw [hT, hE]
  | call target =>
    simp only [checkInstruction, CheckContext.callSignature?, validationContext,
      checkIndex_callSignature?_eq]
  | localGet x | localGetObject x | localSet x =>
    have hL := hLocEq x
    simp only [CheckContext.localKind?, validationContext] at hL ⊢
    simp only [checkInstruction, CheckContext.localKind?, hL]
  | globalGet _ _ | globalSet _ _ =>
    simp only [checkInstruction, CheckContext.globalKinds, Module.checkIndex, validationContext]
  | _ => rfl
termination_by sizeOf op
decreasing_by all_goals (simp_wf; first | done | omega)

private theorem checkInstructions_unindexed_eq_indexed
    (m : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (hNodup : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup)
    (labels : List LabelTarget) (stack? : Option OperandStack)
    (ops : List Fir.Wasm.Instruction) :
    checkInstructions { module := m, function := f, locals := (f.params ++ f.locals).toList, labels }
      stack? ops =
    checkInstructions { validationContext m.checkIndex m f with labels } stack? ops := by
  cases ops with
  | nil => rfl
  | cons op rest =>
    rw [checkInstructions_cons, checkInstructions_cons]
    rw [checkInstruction_unindexed_eq_indexed m f hNodup labels stack? op]
    cases checkInstruction { validationContext m.checkIndex m f with labels } stack? op with
    | error _ => rfl
    | ok flow =>
      simp only [Bind.bind, Except.bind]
      rw [checkInstructions_unindexed_eq_indexed m f hNodup labels flow.fallthrough rest]
termination_by sizeOf ops
decreasing_by all_goals (simp_wf; first | done | omega)

end

/-- When a validated function body has a reachable fallthrough, its adapter
`functionTerminal` is empty (`[]`). -/
theorem functionTerminal_eq_nil_of_fallthrough_some
    {m : Fir.Wasm.Module} {f : Fir.Wasm.Function} {flow : Flow}
    (hVal : validateFunction m f = .ok ())
    (hCheck : checkInstructions (validationContext m.checkIndex m f) (some []) f.body = .ok flow)
    (hSome : flow.fallthrough.isSome = true) :
    functionTerminal m f = [] := by
  have hNodup := localNamesNodup_of_validateFunction m f hVal
  unfold functionTerminal
  dsimp only
  rw [checkInstructions_unindexed_eq_indexed m f hNodup [] (some []) f.body]
  change (match checkInstructions (validationContext m.checkIndex m f) (some []) f.body with
    | .ok fl => if fl.fallthrough.isNone then _ else [] | .error _ => []) = []
  rw [hCheck]
  dsimp only
  cases hF : flow.fallthrough with
  | none => simp [hF] at hSome
  | some _ => rfl

/-! ### Connecting `callIndex?` and `callSignature?` on validated modules -/

private theorem array_findIdx?_to_find? {α : Type} (xs : Array α) (p : α → Bool) {i : Nat}
    (hIdx : xs.findIdx? p = some i) :
    ∃ (h : i < xs.size), p (xs[i]'h) = true ∧ xs.find? p = some (xs[i]'h) := by
  have hLoop : ∀ k, (∀ j, j < k → (hj : j < xs.size) → p (xs[j]'hj) = false) →
      Array.findIdx?.loop p xs k = some i →
      ∃ (h : i < xs.size), p (xs[i]'h) = true ∧
        ∀ j, j < i → (hj : j < xs.size) → p (xs[j]'hj) = false := by
    intro k hPrev hEq
    induction hDiff : xs.size - k generalizing k with
    | zero =>
      unfold Array.findIdx?.loop at hEq
      have hGe : ¬ k < xs.size := by omega
      simp [hGe] at hEq
    | succ d ih =>
      have hk : k < xs.size := by omega
      unfold Array.findIdx?.loop at hEq
      simp only [hk, ↓reduceDIte] at hEq
      cases hpk : p (xs[k]'hk) with
      | true =>
        simp only [hpk, ↓reduceIte, Option.some.injEq] at hEq
        subst hEq
        exact ⟨hk, hpk, hPrev⟩
      | false =>
        simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hEq
        apply ih (k + 1) _ hEq (by omega)
        intro j hj hjs
        by_cases hjk : j = k
        · subst hjk; exact hpk
        · exact hPrev j (by omega) hjs
  obtain ⟨hi, hpi, hBefore⟩ := hLoop 0 (fun _ h => by omega) hIdx
  refine ⟨hi, hpi, ?_⟩
  rw [Array.find?_eq_some_iff_getElem]
  exact ⟨hpi, i, hi, rfl, fun j hji => by
    have hF := hBefore j hji (Nat.lt_trans hji hi)
    simp [hF]⟩

private theorem array_findIdx?_none_to_find?_none {α : Type} (xs : Array α) (p : α → Bool)
    (hNone : xs.findIdx? p = none) :
    xs.find? p = none := by
  have hAll : ∀ k, Array.findIdx?.loop p xs k = none →
      ∀ j, k ≤ j → (hj : j < xs.size) → p (xs[j]'hj) = false := by
    intro k hEq
    induction hDiff : xs.size - k generalizing k with
    | zero => intro j hkj hj; omega
    | succ d ih =>
      have hk : k < xs.size := by omega
      unfold Array.findIdx?.loop at hEq
      simp only [hk, ↓reduceDIte] at hEq
      cases hpk : p (xs[k]'hk) with
      | true => simp [hpk] at hEq
      | false =>
        simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hEq
        intro j hkj hj
        by_cases hjk : j = k
        · subst hjk; exact hpk
        · exact ih (k + 1) hEq (by omega) j (by omega) hj
  rw [Array.find?_eq_none]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
  have hF := hAll 0 hNone j (Nat.zero_le j) hj
  simp [hF]

private theorem import_beq_sig_op {a e : Fir.Wasm.Import} (h : (a == e) = true) :
    a.signature = e.signature ∧ a.operation? = e.operation? := by
  cases a with
  | mk k1 m1 i1 s1 ext1 =>
    cases e with
    | mk k2 m2 i2 s2 ext2 =>
      change Fir.Wasm.instBEqImport.beq _ _ = true at h
      simp [Fir.Wasm.instBEqImport.beq] at h
      rcases h with ⟨hK, _, _, hS, _⟩
      exact ⟨hS, by simp [Fir.Wasm.Import.operation?, hK]⟩

private theorem validateImportPrefix_runtime_sig
    (expected actual : List Fir.Wasm.Import) (idx : Nat)
    (hVal : validateImportPrefix expected actual idx = .ok ())
    (hExpSig : ∀ imp ∈ expected, ∀ op, imp.operation? = some op → imp.signature = op.signature) :
    ∀ imp ∈ actual, ∀ op, imp.operation? = some op → imp.signature = op.signature := by
  induction expected generalizing actual idx with
  | nil =>
    intro imp hMem op hOp
    unfold validateImportPrefix at hVal
    have hGo : ∀ (xs : List Fir.Wasm.Import) (k : Nat),
        validateImportPrefix.go xs k = .ok () →
        ∀ a ∈ xs, ∀ o, a.operation? = some o → a.signature = o.signature := by
      intro xs k hG
      induction xs generalizing k with
      | nil => intro _ hm; cases hm
      | cons a rest ihr =>
        unfold validateImportPrefix.go at hG
        cases hKey : a.key with
        | runtime _ =>
          simp [hKey, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hG
        | external _ =>
          simp only [hKey] at hG
          cases hExt : a.externalTypes? with
          | none => simp [hExt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hG
          | some types =>
            simp only [hExt] at hG
            cases hSig : types.signature with
            | error _ => simp [hSig, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hG
            | ok s =>
              simp only [hSig, Bind.bind, Except.bind] at hG
              split at hG
              · intro x hx o ho
                rcases List.mem_cons.mp hx with rfl | hTail
                · simp [Fir.Wasm.Import.operation?, hKey] at ho
                · exact ihr (k + 1) hG x hTail o ho
              · simp [throw, throwThe, MonadExceptOf.throw] at hG
    exact hGo actual idx hVal imp hMem op hOp
  | cons e restExp ih =>
    cases actual with
    | nil => simp [validateImportPrefix, throw, throwThe, MonadExceptOf.throw] at hVal
    | cons a restAct =>
      simp only [validateImportPrefix, Bind.bind, Except.bind] at hVal
      split at hVal
      · rename_i hEq
        obtain ⟨hSigAE, hOpAE⟩ := import_beq_sig_op hEq
        intro imp hMem op hOp
        rcases List.mem_cons.mp hMem with rfl | hTail
        · rw [hSigAE]
          exact hExpSig e (List.mem_cons_self ..) op (hOpAE ▸ hOp)
        · exact ih restAct (idx + 1) hVal
            (fun x hx => hExpSig x (List.mem_cons_of_mem _ hx)) imp hTail op hOp
      · simp [throw, throwThe, MonadExceptOf.throw] at hVal

private theorem shape_throw_sim {α β : Type} (e : SymbolicError) (k : α → Except SymbolicError β) :
    ((throw e : Except SymbolicError α) >>= k) = .error e := rfl

private theorem runtimeImport_sig_of_validateModule
    {m : Fir.Wasm.Module} (hValid : validateModule m = .ok ())
    {imp : Fir.Wasm.Import} (hMem : imp ∈ m.imports.toList)
    {op : RuntimeOp} (hOp : imp.operation? = some op) :
    imp.signature = op.signature := by
  have hPref : validateImportPrefix
      (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 = .ok () := by
    unfold validateModule at hValid
    obtain ⟨_, hShape, _⟩ := validator_bind_ok hValid
    cases h1 : validateImportPrefix
        (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 with
    | ok u => cases u; rfl
    | error err =>
      exfalso
      simp only [validateModuleShapeWithIndex, h1, shape_throw_sim] at hShape
      repeat' first
        | contradiction
        | obtain ⟨_, _, hShape⟩ := validator_bind_ok hShape
        | split at hShape
  refine validateImportPrefix_runtime_sig _ _ 0 hPref ?_ imp hMem op hOp
  intro e hEMem o hEOp
  rw [Array.toList_mapIdx] at hEMem
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hEMem
  simp only [List.getElem_mapIdx] at hEq
  subst hEq
  simp [runtimeImport, Fir.Wasm.Import.operation?] at hEOp ⊢
  subst hEOp; rfl

/-- Resolving a symbolic call target in a validated module aligns `callIndex?`
and `m.callSignature?` with either an import slot (`id < m.imports.size`) or
an in-module function slot (`id = m.imports.size + fnIdx`). -/
theorem callIndex_signature_of_validateModule
    {m : Fir.Wasm.Module} (hValid : validateModule m = .ok ())
    {target : CallTarget} {id : Nat} {sig : Signature}
    (hIdx : callIndex? m target = some id)
    (hSig : m.callSignature? target = some sig) :
    (∃ (hLt : id < m.imports.size), (m.imports[id]'hLt).signature = sig) ∨
    (∃ (fnIdx : Nat) (g : Fir.Wasm.Function),
      id = m.imports.size + fnIdx ∧ m.functions[fnIdx]? = some g ∧ g.signature = sig) := by
  cases target with
  | runtime op =>
    simp only [callIndex?, findImportTarget?] at hIdx
    obtain ⟨hLt, hMatch, _⟩ := array_findIdx?_to_find? m.imports _ hIdx
    have hOp : (m.imports[id]'hLt).operation? = some op := beq_iff_eq.mp hMatch
    have hSigEq : sig = op.signature := by
      unfold Module.callSignature? at hSig
      dsimp only at hSig
      split at hSig
      · exact (Option.some.inj hSig).symm
      · cases hSig
    left
    exact ⟨hLt, (runtimeImport_sig_of_validateModule hValid (Array.getElem_mem_toList hLt) hOp).trans hSigEq.symm⟩
  | declaration name =>
    simp only [callIndex?, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hIdx
    cases hImp : findImportTarget? m (.declaration name) with
    | some impId =>
      rw [hImp] at hIdx
      simp only [Option.some.injEq] at hIdx
      subst impId
      obtain ⟨hLt, _, hFind⟩ := array_findIdx?_to_find? m.imports _ hImp
      simp only [Module.callSignature?, hFind, Option.some.injEq] at hSig
      exact Or.inl ⟨hLt, hSig⟩
    | none =>
      rw [hImp] at hIdx
      have hImpFindNone := array_findIdx?_none_to_find?_none m.imports _ hImp
      simp only [findFunctionTarget?] at hIdx
      cases hFn : m.functions.findIdx? (·.name == name) with
      | none => simp [hFn] at hIdx
      | some fnIdx =>
        simp only [hFn, Option.map_some, Option.some.injEq] at hIdx
        subst id
        obtain ⟨hLt, _, hFnFind⟩ := array_findIdx?_to_find? m.functions _ hFn
        simp only [Module.callSignature?, hImpFindNone, hFnFind, Option.map_some,
          Option.some.injEq] at hSig
        exact Or.inr ⟨fnIdx, m.functions[fnIdx]'hLt, rfl, Array.getElem?_eq_getElem hLt, hSig⟩

/-! ### Helper abbreviations for rewritten vs unrewritten function contexts -/

def postLabels (f : Fir.Wasm.Function) (rewritten : Bool) (labels : LabelContext) : LabelContext :=
  labels ++ if rewritten then [some (freshLoopLabel f)] else []

def postOps (f : Fir.Wasm.Function) (rewritten : Bool) (ops : List Fir.Wasm.Instruction) :
    List Fir.Wasm.Instruction :=
  if rewritten then
    (rewriteInstructions f (freshLoopLabel f) (restartInstructions f (freshLoopLabel f)) ops).1
  else
    ops

def postOptLoopFrame (res : Fir.Wasm.Emit.TailCall.Result) (f : Fir.Wasm.Function)
    (rewritten : Bool) (postBody : Wasm.Program) : List StructuredWasmFrame :=
  if rewritten then
    let loopBody := if functionBodyFallsThrough f then postBody ++ [.ret] else postBody
    [.loop 0 0 [] loopBody (functionTerminal res.module (rewriteFunction f).1)]
  else
    []

/-! ### Local-slot agreement invariant -/

/-- Agreement between `pre` and `post` locals inside an active invocation of `f`. -/
structure LocalAgreement (f : Fir.Wasm.Function) (rewritten : Bool)
    (assigned : FVarNames) (preLoc postLoc : Wasm.Locals) : Prop where
  paramsEq : preLoc.params = postLoc.params
  valuesEq : preLoc.values = postLoc.values
  paramsLen : preLoc.params.length = f.params.size
  localsLenPre : preLoc.locals.length = f.locals.size
  localsLenPost : postLoc.locals.length = f.locals.size
  unrewrittenEq : rewritten = false → preLoc.locals = postLoc.locals
  agreeOn : ∀ (j : Nat) (h : j < f.locals.size),
    (containsFVar assigned (f.locals[j]'h).1 = true ∨
     containsFVar (localsNeedingInitialization f) (f.locals[j]'h).1 = true) →
    preLoc.locals[j]? = postLoc.locals[j]?

theorem LocalAgreement.weaken {f : Fir.Wasm.Function} {rewritten : Bool}
    {a₁ a₂ : FVarNames} {preLoc postLoc : Wasm.Locals}
    (h : LocalAgreement f rewritten a₂ preLoc postLoc) (hSub : FVarSubset a₁ a₂) :
    LocalAgreement f rewritten a₁ preLoc postLoc :=
  { h with
    agreeOn := fun j hj hOr =>
      h.agreeOn j hj (hOr.elim (fun h1 => Or.inl (hSub _ h1)) Or.inr) }

theorem LocalAgreement.withValues {f : Fir.Wasm.Function} {rewritten : Bool}
    {a : FVarNames} {preLoc postLoc : Wasm.Locals}
    (h : LocalAgreement f rewritten a preLoc postLoc) (vs : List Wasm.Value) :
    LocalAgreement f rewritten a { preLoc with values := vs } { postLoc with values := vs } :=
  { paramsEq := h.paramsEq
    valuesEq := rfl
    paramsLen := h.paramsLen
    localsLenPre := h.localsLenPre
    localsLenPost := h.localsLenPost
    unrewrittenEq := h.unrewrittenEq
    agreeOn := h.agreeOn }

theorem LocalAgreement.of_eq {f : Fir.Wasm.Function} {rewritten : Bool}
    {a : FVarNames} {loc : Wasm.Locals}
    (hP : loc.params.length = f.params.size) (hL : loc.locals.length = f.locals.size) :
    LocalAgreement f rewritten a loc loc :=
  ⟨rfl, rfl, hP, hL, hL, fun _ => rfl, fun _ _ _ => rfl⟩

theorem LocalAgreement.get_eq {f : Fir.Wasm.Function} {rewritten : Bool}
    {assigned : FVarNames} {preLoc postLoc : Wasm.Locals}
    (hAgree : LocalAgreement f rewritten assigned preLoc postLoc)
    {x : FVarId} {slot : Nat}
    (hSlot : findFVar? (f.params.toList ++ f.locals.toList) x = some slot)
    (hTracked : isFunctionLocal (functionLocalNames f) x = true →
      containsFVar assigned x = true ∨ containsFVar (localsNeedingInitialization f) x = true) :
    preLoc.get slot = postLoc.get slot ∧ ∃ v, preLoc.get slot = some v := by
  obtain ⟨entry, hAt, hName⟩ := findFVar?_eq_some_inv hSlot
  by_cases hInP : slot < f.params.size
  · have hInPre : slot < preLoc.params.length := by have := hAgree.paramsLen; omega
    have hInPost : slot < postLoc.params.length := by rw [← hAgree.paramsEq]; exact hInPre
    refine ⟨by simp [Wasm.Locals.get, hInPost, hAgree.paramsEq],
      preLoc.params[slot]'hInPre, by simp [Wasm.Locals.get, hInPre]⟩
  · have hAtL : f.locals.toList[slot - f.params.size]? = some entry := by
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hInP)] at hAt
      simpa using hAt
    have hj : slot - f.params.size < f.locals.size := by
      have := (List.getElem?_eq_some_iff.mp hAtL).1; simpa using this
    have hEntryEq : f.locals[slot - f.params.size]'hj = entry := by
      have := (List.getElem?_eq_some_iff.mp hAtL).2; simpa using this
    have hIsLoc : isFunctionLocal (functionLocalNames f) x = true := by
      unfold isFunctionLocal
      rw [functionLocalNames_contains_iff]
      exact ⟨slot - f.params.size, hj, by rw [hEntryEq, hName]⟩
    have hTr := hTracked hIsLoc
    have hSameFVar : (f.locals[slot - f.params.size]'hj).1.name = x.name := by
      rw [hEntryEq, hName]
    have hTr' : containsFVar assigned (f.locals[slot - f.params.size]'hj).1 = true ∨
        containsFVar (localsNeedingInitialization f) (f.locals[slot - f.params.size]'hj).1 = true := by
      simpa [containsFVar, hSameFVar] using hTr
    have hLocEq := hAgree.agreeOn (slot - f.params.size) hj hTr'
    have hNotPPre : ¬ slot < preLoc.params.length := by have := hAgree.paramsLen; omega
    have hNotPPost : ¬ slot < postLoc.params.length := by rw [← hAgree.paramsEq]; exact hNotPPre
    have hInLPre : slot < preLoc.params.length + preLoc.locals.length := by
      have := hAgree.paramsLen; have := hAgree.localsLenPre; omega
    have hInLPost : slot < postLoc.params.length + postLoc.locals.length := by
      rw [← hAgree.paramsEq]; have := hAgree.paramsLen; have := hAgree.localsLenPost; omega
    have hSubPre : slot - preLoc.params.length = slot - f.params.size := by rw [hAgree.paramsLen]
    have hSubPost : slot - postLoc.params.length = slot - f.params.size := by
      rw [← hAgree.paramsEq, hAgree.paramsLen]
    have hIdxPre : slot - f.params.size < preLoc.locals.length := by
      have := hAgree.localsLenPre; omega
    refine ⟨?_, preLoc.locals[slot - f.params.size]'hIdxPre, ?_⟩
    · simp [Wasm.Locals.get, hNotPPre, hNotPPost, hInLPre, hInLPost, hSubPre, hSubPost, hLocEq]
    · simp [Wasm.Locals.get, hNotPPre, hInLPre, hSubPre, List.getElem?_eq_getElem hIdxPre]

theorem LocalAgreement.set_preserves {f : Fir.Wasm.Function} {rewritten : Bool}
    {assigned : FVarNames} {preLoc postLoc : Wasm.Locals}
    (hAgree : LocalAgreement f rewritten assigned preLoc postLoc)
    (hNodup : ((f.params ++ f.locals).toList.map (·.1.name)).Nodup)
    {x : FVarId} {slot : Nat} (v : Wasm.Value) (vs : List Wasm.Value)
    (hSlot : findFVar? (f.params.toList ++ f.locals.toList) x = some slot) :
    ∃ preLoc' postLoc',
      ({ preLoc with values := vs } : Wasm.Locals).set? slot v = some preLoc' ∧
      ({ postLoc with values := vs } : Wasm.Locals).set? slot v = some postLoc' ∧
      LocalAgreement f rewritten
        (if isFunctionLocal (functionLocalNames f) x then insertFVar assigned x else assigned)
        preLoc' postLoc' := by
  obtain ⟨entry, hAt, hName⟩ := findFVar?_eq_some_inv hSlot
  by_cases hInP : slot < f.params.size
  · have hNotLoc : isFunctionLocal (functionLocalNames f) x = false := by
      by_cases h : isFunctionLocal (functionLocalNames f) x = true
      · exfalso
        unfold isFunctionLocal at h
        rw [functionLocalNames_contains_iff] at h
        obtain ⟨j, hj, hNameJ⟩ := h
        have hNodup' : ((f.params.toList ++ f.locals.toList).map (·.1.name)).Nodup := by
          simpa [Array.toList_append] using hNodup
        rw [List.map_append, List.nodup_append] at hNodup'
        have hAtP : f.params.toList[slot]? = some entry := by
          rw [List.getElem?_append_left (by simpa using hInP)] at hAt
          exact hAt
        have hMemP : x.name ∈ f.params.toList.map (·.1.name) :=
          List.mem_map.mpr ⟨entry, List.mem_of_getElem? hAtP, hName⟩
        have hMemL : x.name ∈ f.locals.toList.map (·.1.name) :=
          List.mem_map.mpr ⟨f.locals[j]'hj, Array.getElem_mem_toList hj, hNameJ⟩
        exact hNodup'.2.2 x.name hMemP x.name hMemL rfl
      · cases hb : isFunctionLocal (functionLocalNames f) x <;> simp_all
    have hInPre : slot < preLoc.params.length := by have := hAgree.paramsLen; omega
    have hInPost : slot < postLoc.params.length := by rw [← hAgree.paramsEq]; exact hInPre
    refine ⟨{ preLoc with params := preLoc.params.set slot v, values := vs },
      { postLoc with params := postLoc.params.set slot v, values := vs },
      by simp [Wasm.Locals.set?, hInPre],
      by simp [Wasm.Locals.set?, hInPost], ?_⟩
    simp only [hNotLoc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp [hAgree.paramsEq], rfl, by simp [hAgree.paramsLen],
      hAgree.localsLenPre, hAgree.localsLenPost, hAgree.unrewrittenEq, hAgree.agreeOn⟩
  · have hAtL : f.locals.toList[slot - f.params.size]? = some entry := by
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hInP)] at hAt
      simpa using hAt
    have hj : slot - f.params.size < f.locals.size := by
      have := (List.getElem?_eq_some_iff.mp hAtL).1; simpa using this
    have hEntryEq : f.locals[slot - f.params.size]'hj = entry := by
      have := (List.getElem?_eq_some_iff.mp hAtL).2; simpa using this
    have hIsLoc : isFunctionLocal (functionLocalNames f) x = true := by
      unfold isFunctionLocal
      rw [functionLocalNames_contains_iff]
      exact ⟨slot - f.params.size, hj, by rw [hEntryEq, hName]⟩
    have hNotPPre : ¬ slot < preLoc.params.length := by have := hAgree.paramsLen; omega
    have hNotPPost : ¬ slot < postLoc.params.length := by rw [← hAgree.paramsEq]; exact hNotPPre
    have hInLPre : slot < preLoc.params.length + preLoc.locals.length := by
      have := hAgree.paramsLen; have := hAgree.localsLenPre; omega
    have hInLPost : slot < postLoc.params.length + postLoc.locals.length := by
      rw [← hAgree.paramsEq]; have := hAgree.paramsLen; have := hAgree.localsLenPost; omega
    have hSubPre : slot - preLoc.params.length = slot - f.params.size := by rw [hAgree.paramsLen]
    have hSubPost : slot - postLoc.params.length = slot - f.params.size := by
      rw [← hAgree.paramsEq, hAgree.paramsLen]
    refine ⟨{ preLoc with locals := preLoc.locals.set (slot - f.params.size) v, values := vs },
      { postLoc with locals := postLoc.locals.set (slot - f.params.size) v, values := vs },
      by simp [Wasm.Locals.set?, hNotPPre, hInLPre, hSubPre],
      by simp [Wasm.Locals.set?, hNotPPost, hInLPost, hSubPost], ?_⟩
    simp only [hIsLoc, ↓reduceIte]
    refine ⟨hAgree.paramsEq, rfl, hAgree.paramsLen,
      by simp [hAgree.localsLenPre], by simp [hAgree.localsLenPost],
      fun hUn => by simp [hAgree.unrewrittenEq hUn], ?_⟩
    intro k hk hOr
    by_cases hkEq : k = slot - f.params.size
    · subst hkEq
      have hkPre : slot - f.params.size < preLoc.locals.length := by have := hAgree.localsLenPre; omega
      have hkPost : slot - f.params.size < postLoc.locals.length := by have := hAgree.localsLenPost; omega
      simp [hkPre, hkPost]
    · rw [List.getElem?_set_ne (Ne.symm hkEq), List.getElem?_set_ne (Ne.symm hkEq)]
      apply hAgree.agreeOn k hk
      rcases hOr with hIns | hNeed
      · simp only [containsFVar, insertFVar, Std.HashSet.contains_insert, Bool.or_eq_true,
          beq_iff_eq] at hIns
        rcases hIns with hEqName | hOld
        · exfalso
          have hNodup' : ((f.params.toList ++ f.locals.toList).map (·.1.name)).Nodup := by
            simpa [Array.toList_append] using hNodup
          rw [List.map_append, List.nodup_append] at hNodup'
          have hPair := List.pairwise_iff_getElem.mp hNodup'.2.1
          have hNameSame : (f.locals[k]'hk).1.name = (f.locals[slot - f.params.size]'hj).1.name := by
            rw [hEntryEq, hName, ← hEqName]
          rcases Nat.lt_or_gt_of_ne hkEq with hlt | hgt
          · exact hPair k (slot - f.params.size) (by simpa using hk) (by simpa using hj) hlt
              (by simpa using hNameSame)
          · exact hPair (slot - f.params.size) k (by simpa using hj) (by simpa using hk) hgt
              (by simpa using hNameSame.symm)
        · exact Or.inl hOld
      · exact Or.inr hNeed

/-! ### Flow & analysis subsumption -/

def FlowSub (sub sup : Flow) : Prop :=
  sub.fallthrough = sup.fallthrough ∧ ∀ b ∈ sub.branches, b ∈ sup.branches

theorem FlowSub.refl (f : Flow) : FlowSub f f := ⟨rfl, fun _ h => h⟩

theorem FlowSub.trans {a b c : Flow} (h1 : FlowSub a b) (h2 : FlowSub b c) : FlowSub a c :=
  ⟨h1.1.trans h2.1, fun x hx => h2.2 x (h1.2 x hx)⟩

def AnalyzeSub (sub sup : AssignmentFlow) : Prop :=
  (∀ a, AssignmentFlow.fallthrough sub = some a →
    ∃ a', AssignmentFlow.fallthrough sup = some a' ∧ FVarSubset a' a) ∧
  (∀ lbl a, (lbl, a) ∈ AssignmentFlow.branches sub → (lbl, a) ∈ AssignmentFlow.branches sup) ∧
  FVarSubset (AssignmentFlow.needsInitialization sub) (AssignmentFlow.needsInitialization sup)

theorem AnalyzeSub.refl (a : AssignmentFlow) : AnalyzeSub a a :=
  ⟨fun x hx => ⟨x, hx, FVarSubset.refl x⟩, fun _ _ h => h, FVarSubset.refl _⟩

theorem AnalyzeSub.trans {a b c : AssignmentFlow} (h1 : AnalyzeSub a b) (h2 : AnalyzeSub b c) :
    AnalyzeSub a c :=
  ⟨fun x hx => by
      obtain ⟨y, hy, hxy⟩ := h1.1 x hx
      obtain ⟨z, hz, hyz⟩ := h2.1 y hy
      exact ⟨z, hz, hyz.trans hxy⟩,
   fun lbl x hx => h2.2.1 lbl x (h1.2.1 lbl x hx),
   h1.2.2.trans h2.2.2⟩

/-! ### Synchronized inner control frames (`block`, `loop`, `ifElse`) -/

inductive InnerFramesRel (m : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (rewritten : Bool) (preOuter postOuter : Wasm.Program) :
    List LabelTarget → LabelContext → Wasm.Program → Wasm.Program →
    Flow → AssignmentFlow →
    List StructuredWasmFrame → List StructuredWasmFrame → Prop where
  | nil {exitFlow : Flow} {exitAnalyze : AssignmentFlow}
      (hBranches : exitFlow.branches = [])
      (hResult : ∀ s, exitFlow.fallthrough = some s → stackMatches s f.results.toList = true)
      (hOuterFall : exitFlow.fallthrough.isSome = true →
        preOuter = [] ∧ postOuter = if rewritten then [.ret] else [])
      (hNeeds : FVarSubset (AssignmentFlow.needsInitialization exitAnalyze)
        (localsNeedingInitialization f)) :
      InnerFramesRel m f rewritten preOuter postOuter
        [] [] preOuter postOuter exitFlow exitAnalyze [] []
  | block {checkLabels : List LabelTarget} {adaptLabels : LabelContext}
      {parentOuterPre parentOuterPost : Wasm.Program}
      {label : FVarId} {body restSrc : List Fir.Wasm.Instruction}
      {restPre restPost : Wasm.Program}
      {entryStack : OperandStack} {belowStack : List Wasm.Value}
      {entryAssigned entryNeeds : FVarNames}
      {blkFlow bodyFlow restFlow parentFlow : Flow}
      {bodyAnalyze parentAnalyze : AssignmentFlow}
      {framesPre framesPost : List StructuredWasmFrame}
      (hBelowLen : belowStack.length = entryStack.length)
      (hLabelFresh : rewritten = true → label.name ≠ (freshLoopLabel f).name)
      (hRestFresh : rewritten = true → containsLabel (freshLoopLabel f) restSrc = false)
      (hAdaptRestPre : FirTalos.instructions m f adaptLabels restSrc = .ok restPre)
      (hAdaptRestPost : FirTalos.instructions m f (postLabels f rewritten adaptLabels)
        (postOps f rewritten restSrc) = .ok restPost)
      (hBlkCheck : checkInstruction { validationContext m.checkIndex m f with labels := checkLabels }
        (some entryStack) (.block label body) = .ok blkFlow)
      (hBodyCheck : checkInstructions
        { validationContext m.checkIndex m f with
          labels := { fvarId := label, stack? := some entryStack } :: checkLabels }
        (some entryStack) body = .ok bodyFlow)
      (hRestCheck : checkInstructions { validationContext m.checkIndex m f with labels := checkLabels }
        blkFlow.fallthrough restSrc = .ok restFlow)
      (hFlowSub : FlowSub ⟨restFlow.fallthrough, blkFlow.branches ++ restFlow.branches⟩ parentFlow)
      (hBodyAnalyze : analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds body = bodyAnalyze)
      (hAnalyzeSub : AnalyzeSub
        (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds (.block label body :: restSrc))
        parentAnalyze)
      (hParent : InnerFramesRel m f rewritten preOuter postOuter
        checkLabels adaptLabels parentOuterPre parentOuterPost
        parentFlow parentAnalyze framesPre framesPost) :
      InnerFramesRel m f rewritten preOuter postOuter
        ({ fvarId := label, stack? := some entryStack } :: checkLabels)
        (some label :: adaptLabels) [] [] bodyFlow bodyAnalyze
        (.label 0 belowStack (restPre ++ parentOuterPre) :: framesPre)
        (.label 0 belowStack (restPost ++ parentOuterPost) :: framesPost)
  | loop {checkLabels : List LabelTarget} {adaptLabels : LabelContext}
      {parentOuterPre parentOuterPost : Wasm.Program}
      {label : FVarId} {body restSrc : List Fir.Wasm.Instruction}
      {bodyPre bodyPost restPre restPost : Wasm.Program}
      {entryStack : OperandStack} {belowStack : List Wasm.Value}
      {entryAssigned entryNeeds : FVarNames}
      {loopFlow bodyFlow restFlow parentFlow : Flow}
      {bodyAnalyze parentAnalyze : AssignmentFlow}
      {framesPre framesPost : List StructuredWasmFrame}
      (hBelowLen : belowStack.length = entryStack.length)
      (hLabelFresh : rewritten = true → label.name ≠ (freshLoopLabel f).name)
      (hBodyFresh : rewritten = true → containsLabel (freshLoopLabel f) body = false)
      (hRestFresh : rewritten = true → containsLabel (freshLoopLabel f) restSrc = false)
      (hAdaptBodyPre : FirTalos.instructions m f (some label :: adaptLabels) body = .ok bodyPre)
      (hAdaptBodyPost : FirTalos.instructions m f
        (postLabels f rewritten (some label :: adaptLabels)) (postOps f rewritten body) = .ok bodyPost)
      (hAdaptRestPre : FirTalos.instructions m f adaptLabels restSrc = .ok restPre)
      (hAdaptRestPost : FirTalos.instructions m f (postLabels f rewritten adaptLabels)
        (postOps f rewritten restSrc) = .ok restPost)
      (hLoopCheck : checkInstruction { validationContext m.checkIndex m f with labels := checkLabels }
        (some entryStack) (.loop label body) = .ok loopFlow)
      (hBodyCheck : checkInstructions
        { validationContext m.checkIndex m f with
          labels := { fvarId := label, stack? := some entryStack } :: checkLabels }
        (some entryStack) body = .ok bodyFlow)
      (hRestCheck : checkInstructions { validationContext m.checkIndex m f with labels := checkLabels }
        loopFlow.fallthrough restSrc = .ok restFlow)
      (hFlowSub : FlowSub ⟨restFlow.fallthrough, loopFlow.branches ++ restFlow.branches⟩ parentFlow)
      (hBodyAnalyze : analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds body = bodyAnalyze)
      (hAnalyzeSub : AnalyzeSub
        (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds (.loop label body :: restSrc))
        parentAnalyze)
      (hParent : InnerFramesRel m f rewritten preOuter postOuter
        checkLabels adaptLabels parentOuterPre parentOuterPost
        parentFlow parentAnalyze framesPre framesPost) :
      InnerFramesRel m f rewritten preOuter postOuter
        ({ fvarId := label, stack? := some entryStack } :: checkLabels)
        (some label :: adaptLabels) [] [] bodyFlow bodyAnalyze
        (.loop 0 0 belowStack bodyPre (restPre ++ parentOuterPre) :: framesPre)
        (.loop 0 0 belowStack bodyPost (restPost ++ parentOuterPost) :: framesPost)
  | ifElse {checkLabels : List LabelTarget} {adaptLabels : LabelContext}
      {parentOuterPre parentOuterPost : Wasm.Program}
      {thenBody elseBody restSrc : List Fir.Wasm.Instruction}
      {restPre restPost : Wasm.Program}
      {entryStack branchInput : OperandStack} {belowStack : List Wasm.Value}
      {entryAssigned entryNeeds : FVarNames}
      {ifFlow armFlow restFlow parentFlow : Flow}
      {armAnalyze parentAnalyze : AssignmentFlow}
      {framesPre framesPost : List StructuredWasmFrame}
      (hBelowLen : belowStack.length = branchInput.length)
      (hRestFresh : rewritten = true → containsLabel (freshLoopLabel f) restSrc = false)
      (hAdaptRestPre : FirTalos.instructions m f adaptLabels restSrc = .ok restPre)
      (hAdaptRestPost : FirTalos.instructions m f (postLabels f rewritten adaptLabels)
        (postOps f rewritten restSrc) = .ok restPost)
      (hIfCheck : checkInstruction { validationContext m.checkIndex m f with labels := checkLabels }
        (some entryStack) (.ifElse thenBody elseBody) = .ok ifFlow)
      (hArmFall : ∀ s, armFlow.fallthrough = some s →
        ∃ s', ifFlow.fallthrough = some s' ∧ s'.length = branchInput.length)
      (hArmBranches : ∀ b ∈ armFlow.branches, b ∈ ifFlow.branches)
      (hArmAnalyzeFall : ∀ a, AssignmentFlow.fallthrough armAnalyze = some a →
        ∃ a', AssignmentFlow.fallthrough
          (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds
            (.ifElse thenBody elseBody)) = some a' ∧ FVarSubset a' a)
      (hArmAnalyzeBranches : ∀ lbl a, (lbl, a) ∈ AssignmentFlow.branches armAnalyze →
        (lbl, a) ∈ AssignmentFlow.branches
          (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds
            (.ifElse thenBody elseBody)))
      (hArmAnalyzeNeeds : FVarSubset (AssignmentFlow.needsInitialization armAnalyze)
        (AssignmentFlow.needsInitialization
          (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds
            (.ifElse thenBody elseBody))))
      (hRestCheck : checkInstructions { validationContext m.checkIndex m f with labels := checkLabels }
        ifFlow.fallthrough restSrc = .ok restFlow)
      (hFlowSub : FlowSub ⟨restFlow.fallthrough, ifFlow.branches ++ restFlow.branches⟩ parentFlow)
      (hAnalyzeSub : AnalyzeSub
        (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds
          (.ifElse thenBody elseBody :: restSrc))
        parentAnalyze)
      (hParent : InnerFramesRel m f rewritten preOuter postOuter
        checkLabels adaptLabels parentOuterPre parentOuterPost
        parentFlow parentAnalyze framesPre framesPost) :
      InnerFramesRel m f rewritten preOuter postOuter
        checkLabels (none :: adaptLabels) [] [] armFlow armAnalyze
        (.label 0 belowStack (restPre ++ parentOuterPre) :: framesPre)
        (.label 0 belowStack (restPost ++ parentOuterPost) :: framesPost)

theorem InnerFramesRel.all_control {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {rewritten : Bool} {preOuter postOuter : Wasm.Program}
    {cl : List LabelTarget} {al : LabelContext} {op1 op2 : Wasm.Program}
    {ef : Flow} {ea : AssignmentFlow} {fp1 fp2 : List StructuredWasmFrame}
    (h : InnerFramesRel m f rewritten preOuter postOuter cl al op1 op2 ef ea fp1 fp2) :
    (∀ fr ∈ fp1, IsControlFrame fr) ∧ (∀ fr ∈ fp2, IsControlFrame fr) ∧
    fp1.length = al.length ∧ fp2.length = al.length := by
  induction h with
  | nil => exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm), rfl, rfl⟩
  | block _ _ _ _ _ _ _ _ _ _ _ _ ih | loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
      | ifElse _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    refine ⟨?_, ?_, by simp [ih.2.2.1], by simp [ih.2.2.2]⟩
    · intro fr hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · trivial
      · exact ih.1 fr hrest
    · intro fr hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · trivial
      · exact ih.2.1 fr hrest

theorem InnerFramesRel.label_fresh {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {preOuter postOuter : Wasm.Program}
    {cl : List LabelTarget} {al : LabelContext} {op1 op2 : Wasm.Program}
    {ef : Flow} {ea : AssignmentFlow} {fp1 fp2 : List StructuredWasmFrame}
    (h : InnerFramesRel m f true preOuter postOuter cl al op1 op2 ef ea fp1 fp2) :
    LabelFreshIn (freshLoopLabel f) al := by
  induction h with
  | nil => intro c hm; cases hm
  | block _ hFresh _ _ _ _ _ _ _ _ _ _ ih | loop _ hFresh _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro c hm
    rcases List.mem_cons.mp hm with hEq | hTail
    · cases hEq; exact hFresh rfl
    · exact ih c hTail
  | ifElse _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro c hm
    rcases List.mem_cons.mp hm with hEq | hTail
    · cases hEq
    · exact ih c hTail

theorem InnerFramesRel.needs_subset {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {rewritten : Bool} {preOuter postOuter : Wasm.Program}
    {cl : List LabelTarget} {al : LabelContext} {op1 op2 : Wasm.Program}
    {ef : Flow} {ea : AssignmentFlow} {fp1 fp2 : List StructuredWasmFrame}
    (h : InnerFramesRel m f rewritten preOuter postOuter cl al op1 op2 ef ea fp1 fp2) :
    FVarSubset (AssignmentFlow.needsInitialization ea) (localsNeedingInitialization f) := by
  induction h with
  | nil _ _ _ hNeeds => exact hNeeds
  | @block _ _ _ _ label body restSrc _ _ _ _ entryAssigned entryNeeds _ _ _ _ bodyAnalyze _ _ _
      _ _ _ _ _ _ _ _ _ hBodyA hASub _ ih =>
    have hBlkNeeds : FVarSubset (AssignmentFlow.needsInitialization bodyAnalyze)
        (AssignmentFlow.needsInitialization
          (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds
            (.block label body :: restSrc))) := by
      rw [analyzeInstructions]
      dsimp only
      cases hFall : AssignmentFlow.fallthrough
          (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.block label body)) with
      | none =>
        simp only [analyzeInstruction, hBodyA]
        exact FVarSubset.refl _
      | some a' =>
        have hRest := (analyzeInstructions_mono (functionLocalNames f) a'
          (AssignmentFlow.needsInitialization
            (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.block label body)))
          restSrc).1
        simpa [analyzeInstruction, hBodyA] using hRest
    exact (hBlkNeeds.trans hASub.2.2).trans ih
  | @loop _ _ _ _ label body restSrc _ _ _ _ _ _ entryAssigned entryNeeds _ _ _ _ bodyAnalyze _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ hBodyA hASub _ ih =>
    have hLoopNeeds : FVarSubset (AssignmentFlow.needsInitialization bodyAnalyze)
        (AssignmentFlow.needsInitialization
          (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds
            (.loop label body :: restSrc))) := by
      rw [analyzeInstructions]
      dsimp only
      cases hFall : AssignmentFlow.fallthrough
          (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.loop label body)) with
      | none =>
        simp only [analyzeInstruction, hBodyA]
        exact FVarSubset.refl _
      | some a' =>
        have hRest := (analyzeInstructions_mono (functionLocalNames f) a'
          (AssignmentFlow.needsInitialization
            (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.loop label body)))
          restSrc).1
        simpa [analyzeInstruction, hBodyA] using hRest
    exact (hLoopNeeds.trans hASub.2.2).trans ih
  | @ifElse _ _ _ _ thenBody elseBody restSrc _ _ _ _ _ entryAssigned entryNeeds _ _ _ _ armAnalyze _
      _ _ _ _ _ _ _ _ _ _ _ hArmNeeds _ _ hASub _ ih =>
    have hIfNeeds : FVarSubset (AssignmentFlow.needsInitialization armAnalyze)
        (AssignmentFlow.needsInitialization
          (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds
            (.ifElse thenBody elseBody :: restSrc))) := by
      rw [analyzeInstructions]
      dsimp only
      cases hFall : AssignmentFlow.fallthrough
          (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds
            (.ifElse thenBody elseBody)) with
      | none =>
        exact hArmNeeds
      | some a' =>
        have hRest := (analyzeInstructions_mono (functionLocalNames f) a'
          (AssignmentFlow.needsInitialization
            (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds
              (.ifElse thenBody elseBody)))
          restSrc).1
        exact hArmNeeds.trans hRest
    exact (hIfNeeds.trans hASub.2.2).trans ih

/-! ### Synchronized outer call stack -/

inductive CallStackRel (m : Fir.Wasm.Module) (res : Fir.Wasm.Emit.TailCall.Result) :
    Nat → List StructuredWasmFrame → List StructuredWasmFrame → Prop where
  | nil {retArity : Nat} : CallStackRel m res retArity [] []
  | cons {retArity fnIdx : Nat} {f : Fir.Wasm.Function}
      {rewritten : Bool} {preOuter postOuter : Wasm.Program}
      {postBody : Wasm.Program}
      {checkLabels : List LabelTarget} {adaptLabels : LabelContext}
      {curOuterPre curOuterPost : Wasm.Program}
      {callerRem : List Wasm.Value} {preCallerLoc postCallerLoc : Wasm.Locals}
      {restSrc : List Fir.Wasm.Instruction} {restPre restPost : Wasm.Program}
      {remStack : OperandStack} {resultKinds : List AbiKind}
      {callerAssigned callerNeeds : FVarNames}
      {restFlow exitFlow : Flow} {exitAnalyze : AssignmentFlow}
      {innerPre innerPost tailFrames outerPre outerPost : List StructuredWasmFrame}
      (hFnAt : m.functions[fnIdx]? = some f)
      (hRewDef : rewritten = containsDirectSelfTailCall f f.body)
      (hPostBody : rewritten = true →
        FirTalos.instructions m f [some (freshLoopLabel f)]
          (rewriteInstructions f (freshLoopLabel f)
            (restartInstructions f (freshLoopLabel f)) f.body).1 = .ok postBody)
      (hResLen : resultKinds.length = retArity)
      (hRemLen : callerRem.length = remStack.length)
      (hAgree : LocalAgreement f rewritten callerAssigned preCallerLoc postCallerLoc)
      (hRestFresh : rewritten = true → containsLabel (freshLoopLabel f) restSrc = false)
      (hAdaptRestPre : FirTalos.instructions m f adaptLabels restSrc = .ok restPre)
      (hAdaptRestPost : FirTalos.instructions m f (postLabels f rewritten adaptLabels)
        (postOps f rewritten restSrc) = .ok restPost)
      (hRestCheck : checkInstructions { validationContext m.checkIndex m f with labels := checkLabels }
        (some (remStack ++ resultKinds)) restSrc = .ok restFlow)
      (hFlowSub : FlowSub restFlow exitFlow)
      (hAnalyzeSub : AnalyzeSub
        (analyzeInstructions (functionLocalNames f) callerAssigned callerNeeds restSrc)
        exitAnalyze)
      (hInner : InnerFramesRel m f rewritten preOuter postOuter
        checkLabels adaptLabels curOuterPre curOuterPost
        exitFlow exitAnalyze innerPre innerPost)
      (hTail : TailFrameChain f tailFrames)
      (hTailUnrew : rewritten = false → tailFrames = [])
      (hOuter : CallStackRel m res f.results.size outerPre outerPost) :
      CallStackRel m res retArity
        (.call retArity callerRem preCallerLoc (restPre ++ curOuterPre) ::
          (innerPre ++ tailFrames ++ outerPre))
        (.call retArity callerRem postCallerLoc (restPost ++ curOuterPost) ::
          (innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost))

/-! ### The full Wasm-to-Wasm simulation relation `SimState` -/

inductive SimState {σ : Type}
    (m : Fir.Wasm.Module) (res : Fir.Wasm.Emit.TailCall.Result) :
    StructuredWasmState σ → StructuredWasmState σ → Prop where
  | halted (store : Wasm.Store σ) (values : List Wasm.Value) :
      SimState m res ⟨store, .halted values, []⟩ ⟨store, .halted values, []⟩
  | returning {outerPre outerPost : List StructuredWasmFrame}
      (store : Wasm.Store σ) (values : List Wasm.Value)
      (hOuter : CallStackRel m res values.length outerPre outerPost) :
      SimState m res ⟨store, .returning values, outerPre⟩ ⟨store, .returning values, outerPost⟩
  | running {fnIdx : Nat} {f : Fir.Wasm.Function} {rewritten : Bool}
      {preOuter postOuter postBody : Wasm.Program}
      {checkLabels : List LabelTarget} {adaptLabels : LabelContext}
      {curOuterPre curOuterPost : Wasm.Program}
      {store : Wasm.Store σ} {preLoc postLoc : Wasm.Locals}
      {ops : List Fir.Wasm.Instruction} {preProg postProg : Wasm.Program}
      {curStack : OperandStack} {curAssigned curNeeds : FVarNames}
      {curFlow exitFlow : Flow} {exitAnalyze : AssignmentFlow}
      {innerPre innerPost tailFrames outerPre outerPost : List StructuredWasmFrame}
      (hFnAt : m.functions[fnIdx]? = some f)
      (hRewDef : rewritten = containsDirectSelfTailCall f f.body)
      (hPostBody : rewritten = true →
        FirTalos.instructions m f [some (freshLoopLabel f)]
          (rewriteInstructions f (freshLoopLabel f)
            (restartInstructions f (freshLoopLabel f)) f.body).1 = .ok postBody)
      (hAgree : LocalAgreement f rewritten curAssigned preLoc postLoc)
      (hStackLen : preLoc.values.length = curStack.length)
      (hOpsFresh : rewritten = true → containsLabel (freshLoopLabel f) ops = false)
      (hAdaptPre : FirTalos.instructions m f adaptLabels ops = .ok preProg)
      (hAdaptPost : FirTalos.instructions m f (postLabels f rewritten adaptLabels)
        (postOps f rewritten ops) = .ok postProg)
      (hCheck : checkInstructions { validationContext m.checkIndex m f with labels := checkLabels }
        (some curStack) ops = .ok curFlow)
      (hFlowSub : FlowSub curFlow exitFlow)
      (hAnalyzeSub : AnalyzeSub
        (analyzeInstructions (functionLocalNames f) curAssigned curNeeds ops)
        exitAnalyze)
      (hInner : InnerFramesRel m f rewritten preOuter postOuter
        checkLabels adaptLabels curOuterPre curOuterPost
        exitFlow exitAnalyze innerPre innerPost)
      (hTail : TailFrameChain f tailFrames)
      (hTailUnrew : rewritten = false → tailFrames = [])
      (hOuter : CallStackRel m res f.results.size outerPre outerPost) :
      SimState m res
        ⟨store, .running preLoc (preProg ++ curOuterPre),
          innerPre ++ tailFrames ++ outerPre⟩
        ⟨store, .running postLoc (postProg ++ curOuterPost),
          innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩

theorem SimState.store_eq {σ : Type}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {sPre sPost : StructuredWasmState σ}
    (h : SimState m res sPre sPost) : sPre.store = sPost.store := by
  cases h <;> rfl

/-! ### Three-way simulation step outcome -/

inductive SimStepOutcome {σ E R : Type}
    (m : Fir.Wasm.Module) (res : Fir.Wasm.Emit.TailCall.Result)
    (stepPre stepPost : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (sPre sPost : StructuredWasmState σ) : Prop where
  | sameTerminal (b : Behavior E R ExhaustionWitness)
      (hPre : ∀ n, stepPre n sPre = .inl b)
      (hPost : ∀ n, stepPost n sPost = .inl b) :
      SimStepOutcome m res stepPre stepPost classifyTrap sPre sPost
  | bothTrap (trapStore : Wasm.Store σ)
      (hPre : ∀ n, stepPre n sPre = .inl (classifyTrap n trapStore))
      (hPost : ∀ n, stepPost n sPost = .inl (classifyTrap n trapStore)) :
      SimStepOutcome m res stepPre stepPost classifyTrap sPre sPost
  | advance {sPre' sPost' : StructuredWasmState σ}
      (hPre : SimAdvance stepPre sPre sPre')
      (hPost : SimAdvance stepPost sPost sPost')
      (hSim : SimState m res sPre' sPost') :
      SimStepOutcome m res stepPre stepPost classifyTrap sPre sPost

/-! ### Helper lemmas for `SimState.step` -/

private theorem checkInstructions_cons_split {ctx : CheckContext} {stk : Option OperandStack}
    {op : Fir.Wasm.Instruction} {rest : List Fir.Wasm.Instruction} {flow : Flow}
    (h : checkInstructions ctx stk (op :: rest) = .ok flow) :
    ∃ head tail,
      checkInstruction ctx stk op = .ok head ∧
      checkInstructions ctx head.fallthrough rest = .ok tail ∧
      flow = ⟨tail.fallthrough, head.branches ++ tail.branches⟩ := by
  rw [checkInstructions_cons] at h
  cases hHead : checkInstruction ctx stk op with
  | error _ => simp [hHead, Bind.bind, Except.bind] at h
  | ok head =>
    rw [hHead] at h
    cases hTail : checkInstructions ctx head.fallthrough rest with
    | error _ => simp [hTail, Bind.bind, Except.bind] at h
    | ok tail =>
      simp only [hTail, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨head, tail, rfl, hTail, h.symm⟩

private theorem instructions_cons_split {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : LabelContext} {op : Fir.Wasm.Instruction} {rest : List Fir.Wasm.Instruction}
    {prog : Wasm.Program}
    (h : FirTalos.instructions m f labels (op :: rest) = .ok prog) :
    ∃ wOp wRest,
      FirTalos.instruction m f labels op = .ok wOp ∧
      FirTalos.instructions m f labels rest = .ok wRest ∧
      prog = wOp :: wRest := by
  simp only [FirTalos.instructions, Bind.bind, Except.bind, pure, Except.pure] at h
  cases h1 : FirTalos.instruction m f labels op with
  | error _ => simp [h1] at h
  | ok wOp =>
    rw [h1] at h
    cases h2 : FirTalos.instructions m f labels rest with
    | error _ => simp [h2] at h
    | ok wRest =>
      simp only [h2, Except.ok.injEq] at h
      exact ⟨wOp, wRest, rfl, rfl, h.symm⟩

private theorem containsLabel_cons_split {lbl : FVarId} {op : Fir.Wasm.Instruction}
    {rest : List Fir.Wasm.Instruction}
    (h : containsLabel lbl (op :: rest) = false) :
    (collectLabelsInstruction op).any (tcSameFVar lbl) = false ∧
    containsLabel lbl rest = false := by
  unfold containsLabel at h ⊢
  rw [labels_bound] at h ⊢
  rw [collectLabels_eq_flatMap, List.flatMap_cons, List.any_append] at h
  rw [collectLabels_eq_flatMap]
  cases h1 : (collectLabelsInstruction op).any (tcSameFVar lbl) <;>
    cases h2 : (rest.flatMap collectLabelsInstruction).any (tcSameFVar lbl) <;> simp_all

private theorem containsLabel_block_split {lbl label : FVarId}
    {body rest : List Fir.Wasm.Instruction}
    (h : containsLabel lbl (.block label body :: rest) = false) :
    label.name ≠ lbl.name ∧
    containsLabel lbl body = false ∧
    containsLabel lbl rest = false := by
  obtain ⟨hOp, hRest⟩ := containsLabel_cons_split h
  simp only [collectLabelsInstruction, List.any_cons, Bool.or_eq_false_iff] at hOp
  obtain ⟨hOp1, hOp2⟩ := hOp
  refine ⟨fun hEq => by simp [tcSameFVar_def, hEq] at hOp1, ?_, hRest⟩
  unfold containsLabel
  rw [labels_bound]
  exact hOp2

private theorem containsLabel_loop_split {lbl label : FVarId}
    {body rest : List Fir.Wasm.Instruction}
    (h : containsLabel lbl (.loop label body :: rest) = false) :
    label.name ≠ lbl.name ∧
    containsLabel lbl body = false ∧
    containsLabel lbl rest = false := by
  obtain ⟨hOp, hRest⟩ := containsLabel_cons_split h
  simp only [collectLabelsInstruction, List.any_cons, Bool.or_eq_false_iff] at hOp
  obtain ⟨hOp1, hOp2⟩ := hOp
  refine ⟨fun hEq => by simp [tcSameFVar_def, hEq] at hOp1, ?_, hRest⟩
  unfold containsLabel
  rw [labels_bound]
  exact hOp2

private theorem containsLabel_ifElse_split {lbl : FVarId}
    {thenBody elseBody rest : List Fir.Wasm.Instruction}
    (h : containsLabel lbl (.ifElse thenBody elseBody :: rest) = false) :
    containsLabel lbl thenBody = false ∧
    containsLabel lbl elseBody = false ∧
    containsLabel lbl rest = false := by
  obtain ⟨hOp, hRest⟩ := containsLabel_cons_split h
  simp only [collectLabelsInstruction, List.any_append, Bool.or_eq_false_iff] at hOp
  refine ⟨?_, ?_, hRest⟩
  · unfold containsLabel; rw [labels_bound]; exact hOp.1
  · unfold containsLabel; rw [labels_bound]; exact hOp.2

private theorem stackEquivalent_length {a b : OperandStack} (h : stackEquivalent a b = true) :
    a.length = b.length := by
  unfold stackEquivalent at h
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

private theorem popKinds_length_sim {fn : Name} {stack expected rem : OperandStack}
    (h : popKinds fn stack expected = .ok rem) :
    expected.length ≤ stack.length ∧ rem.length = stack.length - expected.length := by
  unfold popKinds at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  · simp at h
  · split at h
    · simp only [Except.ok.injEq] at h
      subst rem
      exact ⟨by omega, by simp⟩
    · simp at h

private theorem self_callSignature_of_validateModule
    {m : Fir.Wasm.Module} {fnIdx : Nat} {f : Fir.Wasm.Function}
    (hValid : validateModule m = .ok ())
    (hFnAt : m.functions[fnIdx]? = some f) :
    m.callSignature? (.declaration f.name) = some f.signature := by
  obtain ⟨hImpNone, hFnIdx, _⟩ := callIndex_self_of_validateModule hValid hFnAt
  have hImpFindNone := array_findIdx?_none_to_find?_none m.imports _ hImpNone
  simp only [findFunctionTarget?] at hFnIdx
  cases hIdx : m.functions.findIdx? (·.name == f.name) with
  | none => simp [hIdx] at hFnIdx
  | some j =>
    simp only [hIdx, Option.map_some, Option.some.injEq] at hFnIdx
    have hjEq : j = fnIdx := by omega
    subst hjEq
    obtain ⟨hLt, _, hFnFind⟩ := array_findIdx?_to_find? m.functions _ hIdx
    have hFEq : m.functions[j]'hLt = f := by
      rw [Array.getElem?_eq_getElem hLt] at hFnAt
      exact Option.some.inj hFnAt
    simp [Module.callSignature?, hImpFindNone, hFnFind, hFEq]

private theorem tail_restart_step {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {pre post : AdaptedModule} {env : Wasm.HostEnv σ}
    (align : AdaptedTailCallAlignment m res pre post)
    (hPreImports : pre.wasmModule.imports = m.imports.toList.map importDecl)
    (hRestartAtomic : RestartInstructionsAtomic isAtomic m)
    {fnIdx : Nat} {f : Fir.Wasm.Function}
    {preOuter postOuter postBody : Wasm.Program}
    {checkLabels : List LabelTarget} {adaptLabels : LabelContext}
    {curOuterPre curOuterPost : Wasm.Program}
    {store : Wasm.Store σ} {preLoc postLoc : Wasm.Locals}
    {preProg postProg tRest : Wasm.Program}
    {curAssigned : FVarNames} {exitFlow : Flow} {exitAnalyze : AssignmentFlow}
    {innerPre innerPost tailFrames outerPre outerPost : List StructuredWasmFrame}
    (hFnAt : m.functions[fnIdx]? = some f)
    (hRew : containsDirectSelfTailCall f f.body = true)
    (hPostBody : FirTalos.instructions m f [some (freshLoopLabel f)]
      (rewriteInstructions f (freshLoopLabel f)
        (restartInstructions f (freshLoopLabel f)) f.body).1 = .ok postBody)
    (hAgree : LocalAgreement f true curAssigned preLoc postLoc)
    (hArgsLen : preLoc.values.length = f.params.size)
    (hPreProg : preProg ++ curOuterPre = .call (m.imports.size + fnIdx) :: tRest)
    (hTRest : TailReturnRest f tRest)
    (hPostProg : postProg = wasmParamSets f.params.size ++ wasmLocalInits f ++ [.br adaptLabels.length])
    (hInner : InnerFramesRel m f true preOuter postOuter
      checkLabels adaptLabels curOuterPre curOuterPost
      exitFlow exitAnalyze innerPre innerPost)
    (hTail : TailFrameChain f tailFrames)
    (hOuter : CallStackRel m res f.results.size outerPre outerPost) :
    SimStepOutcome m res
      (targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env)
      (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
      classifyTrap
      ⟨store, .running preLoc (preProg ++ curOuterPre),
        innerPre ++ tailFrames ++ outerPre⟩
      ⟨store, .running postLoc (postProg ++ curOuterPost),
        innerPost ++ postOptLoopFrame res f true postBody ++ outerPost⟩ := by
  let stepPre := targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env
  let stepPost := targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env
  obtain ⟨fPre, fPost, hPreAt, hPostAt, hP, hL, hR, hPLen, hLLen, hRLen,
    hPreOk, hPostOk, _, _, hRewInfo⟩ := align.funcAligned fnIdx f hFnAt
  obtain ⟨preBody, postBody', hPreBody, hPostBody', hFPreBody, _⟩ := hRewInfo hRew
  rw [hPostBody] at hPostBody'; cases hPostBody'
  have hMemF : f ∈ m.functions.toList := by simpa using Array.mem_of_getElem? hFnAt
  have hValF := validateFunction_ok_of_validateModule m f align.inputValid hMemF
  obtain ⟨_, _, bodyFlow, hBodyCheck, hClosed, hResult⟩ := validateFunction_facts hValF
  have hPreSig := function_preserves_signature hPreOk
  have hPreImpLen : pre.wasmModule.imports.length = m.imports.size := by
    rw [hPreImports]; simp
  have hNotImp : pre.wasmModule.imports[m.imports.size + fnIdx]? = none :=
    List.getElem?_eq_none (by omega)
  have hSubIdx : m.imports.size + fnIdx - pre.wasmModule.imports.length = fnIdx := by omega
  have hNumParams : fPre.numParams = f.params.size := by
    change fPre.params.length = f.params.size; exact hPLen
  have hTakeArgs : (preLoc.values.take fPre.numParams).reverse = preLoc.values.reverse := by
    rw [hNumParams, List.take_of_length_le (Nat.le_of_eq hArgsLen)]
  have hDropArgs : preLoc.values.drop fPre.numParams = [] := by
    rw [hNumParams]; exact List.drop_eq_nil_of_le (Nat.le_of_eq hArgsLen)
  have hPreStep : ∀ n, stepPre n
      ⟨store, .running preLoc (preProg ++ curOuterPre), innerPre ++ tailFrames ++ outerPre⟩ =
      .inr ⟨store, .running (fPre.toLocals preLoc.values.reverse) fPre.body,
        .call f.results.size [] preLoc tRest :: (innerPre ++ tailFrames ++ outerPre)⟩ := by
    intro n
    rw [hPreProg]
    simp [stepPre, targetStepWithTerminal, hNotImp, hSubIdx, hPreAt, hTakeArgs, hDropArgs, hRLen]
  -- Post side: `wasmParamSets` + `wasmLocalInits` + `beginBreak` + `unwind_break_control` + `breakLoopZero`
  have hCtrlAll := hInner.all_control
  have hPostValsLen : postLoc.values.length = f.params.size := by
    rw [← hAgree.valuesEq]; exact hArgsLen
  have hPostParamsLen : postLoc.params.length = f.params.size := by
    rw [← hAgree.paramsEq]; exact hAgree.paramsLen
  have hStepParams := exec_wasmParamSets (isAtomic := isAtomic) (trace := trace)
    (terminal := terminal) (classifyTrap := classifyTrap)
    (mod := post.wasmModule) (env := env)
    hRestartAtomic.2.1 store postLoc
    (wasmLocalInits f ++ (.br adaptLabels.length :: curOuterPost))
    (innerPost ++ postOptLoopFrame res f true postBody ++ outerPost)
    f.params.size hPostParamsLen hPostValsLen
  obtain ⟨kInit, loc', hStepInits, hLocP, hLocV, hLocL, hLocNeed⟩ :=
    exec_wasmLocalInits (isAtomic := isAtomic) (trace := trace)
      (terminal := terminal) (classifyTrap := classifyTrap)
      (mod := post.wasmModule) (env := env)
      store f { postLoc with params := postLoc.values.reverse, values := [] }
      (.br adaptLabels.length :: curOuterPost)
      (innerPost ++ postOptLoopFrame res f true postBody ++ outerPost)
      hRestartAtomic.2.1 (hRestartAtomic.2.2 f hMemF hRew)
      (by simp [hPostValsLen]) hAgree.localsLenPost
  have hBeginBr : ∀ n, stepPost n
      ⟨store, .running loc' (.br adaptLabels.length :: curOuterPost),
        innerPost ++ postOptLoopFrame res f true postBody ++ outerPost⟩ =
      .inr ⟨store, .breaking adaptLabels.length loc',
        innerPost ++ (postOptLoopFrame res f true postBody ++ outerPost)⟩ := by
    intro n; simp [stepPost, targetStepWithTerminal, List.append_assoc]
  have hUnwindBr := unwind_break_control (isAtomic := isAtomic) (trace := trace)
    (terminal := terminal) (classifyTrap := classifyTrap)
    (mod := post.wasmModule) (env := env)
    store loc' 0 innerPost (postOptLoopFrame res f true postBody ++ outerPost) hCtrlAll.2.1
  have hDepthEq : innerPost.length + 0 = adaptLabels.length := by
    simpa using hCtrlAll.2.2.2
  rw [hDepthEq] at hUnwindBr
  let loopBody := if functionBodyFallsThrough f then postBody ++ [.ret] else postBody
  have hBreakLoop : ∀ n, stepPost n
      ⟨store, .breaking 0 loc', postOptLoopFrame res f true postBody ++ outerPost⟩ =
      .inr ⟨store, .running { loc' with values := [] } loopBody,
        postOptLoopFrame res f true postBody ++ outerPost⟩ := by
    intro n; simp [stepPost, targetStepWithTerminal, postOptLoopFrame, loopBody]
  have hPostAll : SilentSteps stepPost (f.params.size + kInit + 1 + innerPost.length + 1)
      ⟨store, .running postLoc (postProg ++ curOuterPost),
        innerPost ++ postOptLoopFrame res f true postBody ++ outerPost⟩
      ⟨store, .running { loc' with values := [] } loopBody,
        postOptLoopFrame res f true postBody ++ outerPost⟩ := by
    rw [hPostProg]
    have hAssoc : (wasmParamSets f.params.size ++ wasmLocalInits f ++ [.br adaptLabels.length]) ++ curOuterPost =
        wasmParamSets f.params.size ++ (wasmLocalInits f ++ (.br adaptLabels.length :: curOuterPost)) := by
      simp [List.append_assoc]
    rw [hAssoc]
    have h1 := hStepParams.trans hStepInits
    have h2 := h1.trans (SilentSteps.single hBeginBr rfl)
    have h3 := h2.trans hUnwindBr
    exact h3.trans (SilentSteps.single hBreakLoop rfl)
  -- Establish `LocalAgreement` and `InnerFramesRel.nil` and `TailFrameChain.cons`
  have hNewAgree : LocalAgreement f true (Std.HashSet.emptyWithCapacity f.locals.size)
      (fPre.toLocals preLoc.values.reverse) { loc' with values := [] } := by
    refine ⟨?_, rfl, by simp [Wasm.Function.toLocals, hArgsLen],
      by simp [Wasm.Function.toLocals, hLLen], hLocL, (fun h => by cases h), ?_⟩
    · simp [Wasm.Function.toLocals, hLocP, hAgree.valuesEq]
    · intro j hj hOr
      rcases hOr with hEmpty | hNeed
      · simp [containsFVar] at hEmpty
      · rw [hLocNeed j hj hNeed]
        simp only [Wasm.Function.toLocals, hPreSig.2.1, List.map_map, List.getElem?_map,
          Array.getElem?_toList, Array.getElem?_eq_getElem hj, Option.map_some, Function.comp]
  have hFallEq := functionBodyFallsThrough_of_checked hBodyCheck
  have hNewInner : InnerFramesRel m f true (functionTerminal m f)
      (if functionBodyFallsThrough f then [.ret] else [])
      [] [] (functionTerminal m f) (if functionBodyFallsThrough f then [.ret] else [])
      bodyFlow (analyzeInstructions (functionLocalNames f)
        (Std.HashSet.emptyWithCapacity f.locals.size)
        (Std.HashSet.emptyWithCapacity f.locals.size) f.body) [] [] := by
    refine InnerFramesRel.nil hClosed hResult ?_ (FVarSubset.refl _)
    intro hSome
    exact ⟨functionTerminal_eq_nil_of_fallthrough_some hValF hBodyCheck hSome,
      by simp [hFallEq, hSome]⟩
  have hNewTail : TailFrameChain f
      (.call f.results.size [] preLoc tRest :: (innerPre ++ tailFrames)) :=
    TailFrameChain.cons hAgree.paramsLen hAgree.localsLenPre hTRest hCtrlAll.1 hTail
  have hLoopBodyEq : postBody ++ (if functionBodyFallsThrough f then [.ret] else []) = loopBody := by
    unfold loopBody; cases functionBodyFallsThrough f <;> simp
  refine .advance
    (SimAdvance.of_single hPreStep)
    (SimAdvance.of_silent hPostAll (by omega))
    ?_
  have hSim := SimState.running (σ := σ) (m := m) (res := res) (rewritten := true)
    (postBody := postBody) (store := store) hFnAt hRew.symm (fun _ => hPostBody)
    hNewAgree (by simp [Wasm.Function.toLocals]) (fun _ => freshLoopLabel_not_contains f)
    hPreBody (by simpa [postLabels, postOps] using hPostBody)
    hBodyCheck (FlowSub.refl _) (AnalyzeSub.refl _) hNewInner
    hNewTail (fun h => by cases h) hOuter
  simpa [hFPreBody, hLoopBodyEq, List.cons_append, List.append_assoc] using hSim

private theorem postOps_cons_nonTail {f : Fir.Wasm.Function} {rewritten : Bool}
    {op : Fir.Wasm.Instruction} {rest : List Fir.Wasm.Instruction}
    (hNot1 : ¬ (rewritten = true ∧ ∃ callee,
      op :: rest = [.call (.declaration callee), .ret] ∧ (callee == f.name) = true))
    (hNot2 : ¬ (rewritten = true ∧ ∃ callee res retId,
      op :: rest = [.call (.declaration callee), .localSet res, .localGet retId, .ret] ∧
      ((callee == f.name && tcSameFVar res retId) && (f.results.size == 1)) = true)) :
    postOps f rewritten (op :: rest) =
      (if rewritten then
        (rewriteInstruction f (freshLoopLabel f) (restartInstructions f (freshLoopLabel f)) op).1
       else op) :: postOps f rewritten rest := by
  cases rewritten with
  | false => rfl
  | true =>
    simp only [postOps, ↓reduceIte]
    rw [rewriteInstructions.eq_def]
    split
    · rename_i callee hEq
      split
      · rename_i hSame
        exact False.elim (hNot1 ⟨rfl, callee, hEq, hSame⟩)
      · cases hEq
        simp only [rewriteInstruction]
        rw [rewriteInstructions.eq_def]
        simp [rewriteInstruction, rewriteInstructions.eq_def]
    · rename_i callee result returned hEq
      split
      · rename_i hSame
        exact False.elim (hNot2 ⟨rfl, callee, result, returned, hEq, hSame⟩)
      · cases hEq
        simp only [rewriteInstruction]
        rw [rewriteInstructions.eq_def]
        simp only [rewriteInstruction]
        rw [rewriteInstructions.eq_def]
        simp only [rewriteInstruction]
        rw [rewriteInstructions.eq_def]
        simp [rewriteInstruction, rewriteInstructions.eq_def]
    · rename_i op' rest' _ _ hEq
      cases hEq
      dsimp only
    · rename_i hEq; cases hEq

private theorem stackMatches_length {s t : OperandStack} (h : stackMatches s t = true) :
    s.length = t.length := by
  unfold stackMatches at h
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

private theorem check_br_target_valid {ctx : CheckContext} {stack : OperandStack}
    {label : FVarId} {flow : Flow}
    (h : checkInstruction ctx (some stack) (.br label) = .ok flow) :
    flow = { fallthrough := none, branches := [label] } := by
  unfold checkInstruction at h
  cases hf : ctx.findLabel? label with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some target =>
    simp only [hf] at h
    cases ht : target.stack? with
    | none => simp [ht, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
    | some expected =>
      simp only [ht, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h
      split at h
      · cases h; rfl
      · simp at h

private theorem checkLocalSet_inv {ctx : CheckContext} {stack : OperandStack}
    {x : FVarId} {flow : Flow}
    (h : checkInstruction ctx (some stack) (.localSet x) = .ok flow) :
    ∃ kind rem,
      ctx.localKind? x = some kind ∧
      popKinds ctx.function.name stack [kind] = .ok rem ∧
      flow = { fallthrough := some rem } := by
  unfold checkInstruction at h
  cases hLK : ctx.localKind? x with
  | none => simp [hLK, throw, throwThe, MonadExceptOf.throw] at h
  | some kind =>
    simp only [hLK, Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind] at h
    cases hPop : popKinds ctx.function.name stack [kind] with
    | error _ => rw [hPop] at h; cases h
    | ok rem =>
      rw [hPop] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨kind, rem, rfl, hPop, h.symm⟩

private theorem checkCall_inv {ctx : CheckContext} {stack : OperandStack}
    {target : CallTarget} {flow : Flow}
    (h : checkInstruction ctx (some stack) (.call target) = .ok flow) :
    ∃ sig rem,
      ctx.callSignature? target = some sig ∧
      popKinds ctx.function.name stack sig.params.toList = .ok rem ∧
      flow = { fallthrough := some (rem ++ sig.results.toList) } := by
  unfold checkInstruction at h
  cases hCSig : ctx.callSignature? target with
  | none => simp [hCSig, throw, throwThe, MonadExceptOf.throw] at h
  | some sig =>
    simp only [hCSig, Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind] at h
    cases hPop : popKinds ctx.function.name stack sig.params.toList with
    | error _ => rw [hPop] at h; cases h
    | ok rem =>
      rw [hPop] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨sig, rem, rfl, hPop, h.symm⟩

private theorem checkIfElse_inv {ctx : CheckContext} {stack : OperandStack}
    {thenBody elseBody : List Fir.Wasm.Instruction} {flow : Flow}
    (h : checkInstruction ctx (some stack) (.ifElse thenBody elseBody) = .ok flow) :
    ∃ branchInput thenFlow elseFlow merged,
      popKinds ctx.function.name stack [.uint32] = .ok branchInput ∧
      checkInstructions ctx (some branchInput) thenBody = .ok thenFlow ∧
      checkInstructions ctx (some branchInput) elseBody = .ok elseFlow ∧
      mergeFallthrough ctx.function.name thenFlow.fallthrough elseFlow.fallthrough = .ok merged ∧
      (∀ s', merged = some s' → stackEquivalent s' branchInput = true) ∧
      flow = { fallthrough := merged, branches := thenFlow.branches ++ elseFlow.branches } := by
  unfold checkInstruction at h
  simp only [Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind] at h
  cases hPop : popKinds ctx.function.name stack [.uint32] with
  | error _ => rw [hPop] at h; cases h
  | ok branchInput =>
    rw [hPop] at h
    dsimp only at h
    cases hT : checkInstructions ctx (some branchInput) thenBody with
    | error _ => rw [hT] at h; cases h
    | ok thenFlow =>
      rw [hT] at h
      dsimp only at h
      cases hE : checkInstructions ctx (some branchInput) elseBody with
      | error _ => rw [hE] at h; cases h
      | ok elseFlow =>
        rw [hE] at h
        dsimp only at h
        cases hM : mergeFallthrough ctx.function.name thenFlow.fallthrough elseFlow.fallthrough with
        | error _ => rw [hM] at h; cases h
        | ok merged =>
          rw [hM] at h
          dsimp only at h
          cases merged with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq] at h
            exact ⟨branchInput, thenFlow, elseFlow, none, rfl, hT, hE, hM,
              (fun _ hs => by cases hs), h.symm⟩
          | some s' =>
            dsimp only at h
            split at h
            · rename_i hEqv
              simp only [pure, Except.pure, Except.ok.injEq] at h
              exact ⟨branchInput, thenFlow, elseFlow, some s', rfl, hT, hE, hM,
                (fun _ hs => by cases hs; exact hEqv), h.symm⟩
            · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem check_ret_valid {ctx : CheckContext} {stack : OperandStack} {flow : Flow}
    (h : checkInstruction ctx (some stack) .ret = .ok flow) :
    stack.length = ctx.function.results.size ∧ flow = { fallthrough := none } := by
  unfold checkInstruction at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  · rename_i hMatch
    cases h
    exact ⟨by simpa using stackMatches_length hMatch, rfl⟩
  · simp at h

private theorem step_break_inner {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {pre post : AdaptedModule} {env : Wasm.HostEnv σ}
    {fnIdx : Nat} {f : Fir.Wasm.Function} {rewritten : Bool}
    {preOuter postOuter postBody : Wasm.Program}
    {cl : List LabelTarget} {al : LabelContext}
    {curOuterPre curOuterPost : Wasm.Program}
    {exitFlow : Flow} {exitAnalyze : AssignmentFlow}
    {innerPre innerPost tailFrames outerPre outerPost : List StructuredWasmFrame}
    (hFnAt : m.functions[fnIdx]? = some f)
    (hRewDef : rewritten = containsDirectSelfTailCall f f.body)
    (hPostBody : rewritten = true →
      FirTalos.instructions m f [some (freshLoopLabel f)]
        (rewriteInstructions f (freshLoopLabel f)
          (restartInstructions f (freshLoopLabel f)) f.body).1 = .ok postBody)
    (hInner : InnerFramesRel m f rewritten preOuter postOuter
      cl al curOuterPre curOuterPost exitFlow exitAnalyze innerPre innerPost)
    (hTail : TailFrameChain f tailFrames)
    (hTailUnrew : rewritten = false → tailFrames = [])
    (hOuter : CallStackRel m res f.results.size outerPre outerPost)
    {store : Wasm.Store σ} {preLoc postLoc : Wasm.Locals}
    {lbl : FVarId} {depth : Nat} {brAssigned : FVarNames}
    (hFind : findLabel? al lbl = some depth)
    (hBrMem : lbl ∈ exitFlow.branches)
    (hBrAnalyze : (lbl, brAssigned) ∈ AssignmentFlow.branches exitAnalyze)
    (hAgree : LocalAgreement f rewritten brAssigned preLoc postLoc) :
    ∃ k sPre' sPost',
      1 ≤ k ∧
      SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env) k
        ⟨store, .breaking depth preLoc, innerPre ++ tailFrames ++ outerPre⟩ sPre' ∧
      SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env) k
        ⟨store, .breaking depth postLoc,
          innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩ sPost' ∧
      SimState m res sPre' sPost' := by
  induction hInner generalizing depth with
  | nil hBranches =>
    simp [hBranches] at hBrMem
  | @block checkLabels adaptLabels parentOuterPre parentOuterPost label body restSrc
      restPre restPost entryStack belowStack entryAssigned entryNeeds
      blkFlow bodyFlow restFlow parentFlow bodyAnalyze parentAnalyze framesPre framesPost
      hBelowLen hLabelFresh hRestFresh hAdaptRestPre hAdaptRestPost
      hBlkCheck hBodyCheck hRestCheck hFlowSub hBodyAnalyze hAnalyzeSub hParent ih =>
    simp only [findLabel?] at hFind
    by_cases hHit : (label.name == lbl.name) = true
    · simp only [hHit, ↓reduceIte, Option.some.injEq] at hFind
      subst depth
      have hSameName : label.name = lbl.name := beq_iff_eq.mp hHit
      have hCaught : bodyFlow.branches.any (·.name == label.name) = true :=
        List.any_eq_true.mpr ⟨lbl, hBrMem, by simp [hSameName]⟩
      have hBlkFall : blkFlow.fallthrough = some entryStack := by
        unfold checkInstruction at hBlkCheck
        simp only [hBodyCheck, hCaught, Bind.bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at hBlkCheck
        cases hBF : bodyFlow.fallthrough with
        | none => simp [hBF] at hBlkCheck; cases hBlkCheck; rfl
        | some sOut =>
          simp only [hBF] at hBlkCheck
          split at hBlkCheck
          · cases hBlkCheck; rfl
          · simp at hBlkCheck
      have hMemExit : (lbl, brAssigned) ∈
          (AssignmentFlow.branches bodyAnalyze).filter (fun (t, _) => tcSameFVar t label) :=
        List.mem_filter.mpr ⟨hBrAnalyze, by simp [tcSameFVar_def, hSameName]⟩
      obtain ⟨afterA, hExitFold, hSubBr⟩ := exits_foldl_subset.2 lbl brAssigned hMemExit
      have hBlkAnalyzeFall :
          AssignmentFlow.fallthrough
            (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.block label body)) =
          some afterA := by
        simp only [analyzeInstruction, hBodyAnalyze]
        exact hExitFold
      have hRestAnalyzeSub :
          AnalyzeSub
            (analyzeInstructions (functionLocalNames f) afterA
              (AssignmentFlow.needsInitialization bodyAnalyze) restSrc)
            parentAnalyze := by
        have hStep : AnalyzeSub
            (analyzeInstructions (functionLocalNames f) afterA
              (AssignmentFlow.needsInitialization bodyAnalyze) restSrc)
            (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds
              (.block label body :: restSrc)) := by
          rw [analyzeInstructions]
          dsimp only
          simp only [hBlkAnalyzeFall]
          have hNeedsEq : AssignmentFlow.needsInitialization
              (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds
                (.block label body)) = AssignmentFlow.needsInitialization bodyAnalyze := by
            simp [analyzeInstruction, hBodyAnalyze]
          rw [hNeedsEq]
          exact ⟨fun a ha => ⟨a, ha, FVarSubset.refl a⟩,
            fun l a hm => List.mem_append_right _ hm, FVarSubset.refl _⟩
        exact hStep.trans hAnalyzeSub
      have hRestFlowSub : FlowSub restFlow parentFlow :=
        FlowSub.trans (b := ⟨restFlow.fallthrough, blkFlow.branches ++ restFlow.branches⟩)
          ⟨rfl, fun b hb => List.mem_append_right _ hb⟩ hFlowSub
      rw [hBlkFall] at hRestCheck
      refine ⟨1,
        ⟨store, .running { preLoc with values := belowStack } (restPre ++ parentOuterPre),
          framesPre ++ tailFrames ++ outerPre⟩,
        ⟨store, .running { postLoc with values := belowStack } (restPost ++ parentOuterPost),
          framesPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩,
        Nat.le_refl 1,
        SilentSteps.single (fun _ => by simp [targetStepWithTerminal]) rfl,
        SilentSteps.single (fun _ => by simp [targetStepWithTerminal]) rfl, ?_⟩
      exact SimState.running hFnAt hRewDef hPostBody
        ((hAgree.withValues belowStack).weaken hSubBr) hBelowLen hRestFresh
        hAdaptRestPre hAdaptRestPost hRestCheck hRestFlowSub hRestAnalyzeSub
        hParent hTail hTailUnrew hOuter
    · have hHitF : (label.name == lbl.name) = false := Bool.eq_false_iff.mpr hHit
      simp only [hHitF, Bool.false_eq_true, ↓reduceIte] at hFind
      cases hFindTail : findLabel? adaptLabels lbl with
      | none => simp [hFindTail] at hFind
      | some d' =>
        simp only [hFindTail, Option.map_some, Option.some.injEq] at hFind
        subst depth
        have hNeName : lbl.name ≠ label.name := fun hEq => hHit (by simp [hEq])
        have hEscFlow : lbl ∈ blkFlow.branches := by
          unfold checkInstruction at hBlkCheck
          simp only [hBodyCheck, Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hBlkCheck
          cases hBF : bodyFlow.fallthrough with
          | none =>
            simp only [hBF] at hBlkCheck; cases hBlkCheck
            exact List.mem_filter.mpr ⟨hBrMem, by simp [hNeName]⟩
          | some sOut =>
            simp only [hBF] at hBlkCheck
            split at hBlkCheck
            · cases hBlkCheck
              exact List.mem_filter.mpr ⟨hBrMem, by simp [hNeName]⟩
            · simp at hBlkCheck
        have hParentBr : lbl ∈ parentFlow.branches :=
          hFlowSub.2 lbl (List.mem_append_left _ hEscFlow)
        have hEscAnalyze : (lbl, brAssigned) ∈
            AssignmentFlow.branches
              (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.block label body)) := by
          simp only [analyzeInstruction, hBodyAnalyze]
          exact List.mem_filter.mpr ⟨hBrAnalyze, by simp [tcSameFVar_def, hNeName]⟩
        have hParentBrA : (lbl, brAssigned) ∈ AssignmentFlow.branches parentAnalyze := by
          apply hAnalyzeSub.2.1
          rw [analyzeInstructions]
          dsimp only
          cases AssignmentFlow.fallthrough
              (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.block label body)) with
          | none => exact hEscAnalyze
          | some _ => exact List.mem_append_left _ hEscAnalyze
        obtain ⟨k, sPre', sPost', hk, hSPre, hSPost, hSim⟩ :=
          ih hFindTail hParentBr hParentBrA
        refine ⟨k + 1, sPre', sPost', by omega, ?_, ?_, hSim⟩
        · exact SilentSteps.succ (fun _ => rfl) rfl hSPre
        · exact SilentSteps.succ (fun _ => rfl) rfl hSPost
  | @loop checkLabels adaptLabels parentOuterPre parentOuterPost label body restSrc
      bodyPre bodyPost restPre restPost entryStack belowStack entryAssigned entryNeeds
      loopFlow bodyFlow restFlow parentFlow bodyAnalyze parentAnalyze framesPre framesPost
      hBelowLen hLabelFresh hBodyFresh hRestFresh hAdaptBodyPre hAdaptBodyPost
      hAdaptRestPre hAdaptRestPost hLoopCheck hBodyCheck hRestCheck hFlowSub
      hBodyAnalyze hAnalyzeSub hParent ih =>
    simp only [findLabel?] at hFind
    by_cases hHit : (label.name == lbl.name) = true
    · simp only [hHit, ↓reduceIte, Option.some.injEq] at hFind
      subst depth
      have hMono : FVarSubset entryAssigned brAssigned := by
        have hM := (analyzeInstructions_mono (functionLocalNames f) entryAssigned entryNeeds body).2.2
        rw [hBodyAnalyze] at hM
        exact hM lbl brAssigned hBrAnalyze
      have hLoopFrame := InnerFramesRel.loop hBelowLen hLabelFresh hBodyFresh hRestFresh
        hAdaptBodyPre hAdaptBodyPost hAdaptRestPre hAdaptRestPost hLoopCheck hBodyCheck
        hRestCheck hFlowSub hBodyAnalyze hAnalyzeSub hParent
      refine ⟨1,
        ⟨store, .running { preLoc with values := belowStack } (bodyPre ++ []),
          (.loop 0 0 belowStack bodyPre (restPre ++ parentOuterPre) :: framesPre) ++ tailFrames ++ outerPre⟩,
        ⟨store, .running { postLoc with values := belowStack } (bodyPost ++ []),
          (.loop 0 0 belowStack bodyPost (restPost ++ parentOuterPost) :: framesPost) ++
            postOptLoopFrame res f rewritten postBody ++ outerPost⟩,
        Nat.le_refl 1,
        SilentSteps.single (fun _ => by simp [targetStepWithTerminal]) rfl,
        SilentSteps.single (fun _ => by simp [targetStepWithTerminal]) rfl, ?_⟩
      exact SimState.running hFnAt hRewDef hPostBody
        ((hAgree.withValues belowStack).weaken hMono) hBelowLen hBodyFresh
        hAdaptBodyPre hAdaptBodyPost hBodyCheck (FlowSub.refl _)
        (by rw [hBodyAnalyze]; exact AnalyzeSub.refl _)
        hLoopFrame hTail hTailUnrew hOuter
    · have hHitF : (label.name == lbl.name) = false := Bool.eq_false_iff.mpr hHit
      simp only [hHitF, Bool.false_eq_true, ↓reduceIte] at hFind
      cases hFindTail : findLabel? adaptLabels lbl with
      | none => simp [hFindTail] at hFind
      | some d' =>
        simp only [hFindTail, Option.map_some, Option.some.injEq] at hFind
        subst depth
        have hNeName : lbl.name ≠ label.name := fun hEq => hHit (by simp [hEq])
        have hEscFlow : lbl ∈ loopFlow.branches := by
          unfold checkInstruction at hLoopCheck
          simp only [hBodyCheck, Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hLoopCheck
          cases hBF : bodyFlow.fallthrough with
          | none =>
            simp only [hBF] at hLoopCheck; cases hLoopCheck
            exact List.mem_filter.mpr ⟨hBrMem, by simp [hNeName]⟩
          | some sOut =>
            simp only [hBF] at hLoopCheck
            split at hLoopCheck
            · cases hLoopCheck
              exact List.mem_filter.mpr ⟨hBrMem, by simp [hNeName]⟩
            · simp at hLoopCheck
        have hParentBr : lbl ∈ parentFlow.branches :=
          hFlowSub.2 lbl (List.mem_append_left _ hEscFlow)
        have hEscAnalyze : (lbl, brAssigned) ∈
            AssignmentFlow.branches
              (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.loop label body)) := by
          simp only [analyzeInstruction, hBodyAnalyze]
          exact List.mem_filter.mpr ⟨hBrAnalyze, by simp [tcSameFVar_def, hNeName]⟩
        have hParentBrA : (lbl, brAssigned) ∈ AssignmentFlow.branches parentAnalyze := by
          apply hAnalyzeSub.2.1
          rw [analyzeInstructions]
          dsimp only
          cases AssignmentFlow.fallthrough
              (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.loop label body)) with
          | none => exact hEscAnalyze
          | some _ => exact List.mem_append_left _ hEscAnalyze
        obtain ⟨k, sPre', sPost', hk, hSPre, hSPost, hSim⟩ :=
          ih hFindTail hParentBr hParentBrA
        refine ⟨k + 1, sPre', sPost', by omega, ?_, ?_, hSim⟩
        · exact SilentSteps.succ (fun _ => rfl) rfl hSPre
        · exact SilentSteps.succ (fun _ => rfl) rfl hSPost
  | @ifElse checkLabels adaptLabels parentOuterPre parentOuterPost thenBody elseBody restSrc
      restPre restPost entryStack branchInput belowStack entryAssigned entryNeeds
      ifFlow armFlow restFlow parentFlow armAnalyze parentAnalyze framesPre framesPost
      hBelowLen hRestFresh hAdaptRestPre hAdaptRestPost hIfCheck hArmFall hArmBranches
      hArmAnalyzeFall hArmAnalyzeBranches hArmAnalyzeNeeds hRestCheck hFlowSub
      hAnalyzeSub hParent ih =>
    simp only [findLabel?] at hFind
    cases hFindTail : findLabel? adaptLabels lbl with
    | none => simp [hFindTail] at hFind
    | some d' =>
      simp only [hFindTail, Option.map_some, Option.some.injEq] at hFind
      subst depth
      have hParentBr : lbl ∈ parentFlow.branches :=
        hFlowSub.2 lbl (List.mem_append_left _ (hArmBranches lbl hBrMem))
      have hParentBrA : (lbl, brAssigned) ∈ AssignmentFlow.branches parentAnalyze := by
        apply hAnalyzeSub.2.1
        rw [analyzeInstructions]
        dsimp only
        cases AssignmentFlow.fallthrough
            (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds
              (.ifElse thenBody elseBody)) with
        | none => exact hArmAnalyzeBranches lbl brAssigned hBrAnalyze
        | some _ => exact List.mem_append_left _ (hArmAnalyzeBranches lbl brAssigned hBrAnalyze)
      obtain ⟨k, sPre', sPost', hk, hSPre, hSPost, hSim⟩ :=
        ih hFindTail hParentBr hParentBrA
      refine ⟨k + 1, sPre', sPost', by omega, ?_, ?_, hSim⟩
      · exact SilentSteps.succ (fun _ => rfl) rfl hSPre
      · exact SilentSteps.succ (fun _ => rfl) rfl hSPost

/-! ### Entering a function (shared by `enterCall` and top-level startup) -/

/-- Starting `pre` at `fPre.body` and `post` at `fPost.body` (taking 1 `enterLoop`
step on `post` if `f` is rewritten, 0 steps otherwise) establishes `SimState`. -/
theorem enter_function_sim {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {pre post : AdaptedModule} {env : Wasm.HostEnv σ}
    (align : AdaptedTailCallAlignment m res pre post)
    {fnIdx : Nat} {f : Fir.Wasm.Function} {fPre fPost : Wasm.Function}
    (hFnAt : m.functions[fnIdx]? = some f)
    (hPreAt : pre.wasmModule.funcs[fnIdx]? = some fPre)
    (hPostAt : post.wasmModule.funcs[fnIdx]? = some fPost)
    (store : Wasm.Store σ) (args : List Wasm.Value)
    (hArgsLen : args.length = f.params.size)
    {outerPre outerPost : List StructuredWasmFrame}
    (hOuter : CallStackRel m res f.results.size outerPre outerPost) :
    ∃ kPost sPost',
      SilentSteps (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env) kPost
        ⟨store, .running (fPost.toLocals args) fPost.body, outerPost⟩ sPost' ∧
      SimState m res
        ⟨store, .running (fPre.toLocals args) fPre.body, outerPre⟩ sPost' := by
  obtain ⟨fPre', fPost', hPreAt', hPostAt', hP, hL, hR, hPLen, hLLen, hRLen,
    hPreOk, hPostOk, _, hUnrewEq, hRewInfo⟩ := align.funcAligned fnIdx f hFnAt
  rw [hPreAt] at hPreAt'; cases hPreAt'
  rw [hPostAt] at hPostAt'; cases hPostAt'
  have hMem : f ∈ m.functions.toList := by simpa using Array.mem_of_getElem? hFnAt
  have hValFn := validateFunction_ok_of_validateModule m f align.inputValid hMem
  obtain ⟨_, _, bodyFlow, hBodyCheck, hClosed, hResult⟩ := validateFunction_facts hValFn
  have hToLocalsEq : fPost.toLocals args = fPre.toLocals args := by
    simp [Wasm.Function.toLocals, hL]
  have hAgree : LocalAgreement f (containsDirectSelfTailCall f f.body)
      (Std.HashSet.emptyWithCapacity f.locals.size)
      (fPre.toLocals args) (fPost.toLocals args) := by
    rw [hToLocalsEq]
    exact LocalAgreement.of_eq (by simp [Wasm.Function.toLocals, hArgsLen])
      (by simp [Wasm.Function.toLocals, hLLen])
  have hStackLen : (fPre.toLocals args).values.length = ([] : OperandStack).length := rfl
  cases hRew : containsDirectSelfTailCall f f.body with
  | false =>
    have hEqFn : fPost = fPre := hUnrewEq hRew
    obtain ⟨preBody, hPreBody, hFPreBody⟩ := function_preserves_body hPreOk
    have hInner : InnerFramesRel m f false (functionTerminal m f) (functionTerminal m f)
        [] [] (functionTerminal m f) (functionTerminal m f)
        bodyFlow (analyzeInstructions (functionLocalNames f)
          (Std.HashSet.emptyWithCapacity f.locals.size)
          (Std.HashSet.emptyWithCapacity f.locals.size) f.body) [] [] := by
      refine InnerFramesRel.nil hClosed hResult ?_ (FVarSubset.refl _)
      intro hSome
      have hTerm := functionTerminal_eq_nil_of_fallthrough_some hValFn hBodyCheck hSome
      exact ⟨hTerm, hTerm⟩
    refine ⟨0, ⟨store, .running (fPost.toLocals args) fPost.body, outerPost⟩,
      SilentSteps.zero _, ?_⟩
    have hSim := SimState.running (σ := σ) (m := m) (res := res) (rewritten := false)
      (postBody := []) (store := store) hFnAt hRew.symm (fun h => by cases h)
      (by simpa [hRew] using hAgree) hStackLen (fun h => by cases h)
      hPreBody (by simpa [postLabels, postOps] using hPreBody)
      hBodyCheck (FlowSub.refl _) (AnalyzeSub.refl _) hInner
      TailFrameChain.nil (fun _ => rfl) hOuter
    simpa [hEqFn, hFPreBody, postOptLoopFrame] using hSim
  | true =>
    obtain ⟨preBody, postBody, hPreBody, hPostBody, hFPreBody, hFPostBody⟩ := hRewInfo hRew
    have hFallEq := functionBodyFallsThrough_of_checked hBodyCheck
    have hInner : InnerFramesRel m f true (functionTerminal m f)
        (if functionBodyFallsThrough f then [.ret] else [])
        [] [] (functionTerminal m f) (if functionBodyFallsThrough f then [.ret] else [])
        bodyFlow (analyzeInstructions (functionLocalNames f)
          (Std.HashSet.emptyWithCapacity f.locals.size)
          (Std.HashSet.emptyWithCapacity f.locals.size) f.body) [] [] := by
      refine InnerFramesRel.nil hClosed hResult ?_ (FVarSubset.refl _)
      intro hSome
      exact ⟨functionTerminal_eq_nil_of_fallthrough_some hValFn hBodyCheck hSome,
        by simp [hFallEq, hSome]⟩
    let loopBody := if functionBodyFallsThrough f then postBody ++ [.ret] else postBody
    have hEnterLoop : ∀ n,
        targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env n
          ⟨store, .running (fPost.toLocals args) fPost.body, outerPost⟩ =
        .inr ⟨store, .running (fPost.toLocals args) loopBody,
          .loop 0 0 [] loopBody (functionTerminal res.module (rewriteFunction f).1) :: outerPost⟩ := by
      intro n
      rw [hFPostBody]
      simp [loopBody, targetStepWithTerminal, Wasm.Function.toLocals]
    refine ⟨1,
      ⟨store, .running (fPost.toLocals args) loopBody,
        .loop 0 0 [] loopBody (functionTerminal res.module (rewriteFunction f).1) :: outerPost⟩,
      SilentSteps.single hEnterLoop rfl, ?_⟩
    have hSim := SimState.running (σ := σ) (m := m) (res := res) (rewritten := true)
      (postBody := postBody) (store := store) hFnAt hRew.symm (fun _ => hPostBody)
      (by simpa [hRew] using hAgree) hStackLen (fun _ => freshLoopLabel_not_contains f)
      hPreBody (by simpa [postLabels, postOps] using hPostBody)
      hBodyCheck (FlowSub.refl _) (AnalyzeSub.refl _) hInner
      TailFrameChain.nil (fun h => by cases h) hOuter
    have hLoopBodyEq : postBody ++ (if functionBodyFallsThrough f then [.ret] else []) = loopBody := by
      unfold loopBody
      cases functionBodyFallsThrough f <;> simp
    simpa [hFPreBody, hLoopBodyEq, postOptLoopFrame] using hSim

/-! ### The Master Simulation Step Theorem (`SimState.step`) -/

private def IsNonControlWasmInst : Wasm.Instruction → Prop
  | .block _ _ _ _ _ | .loop _ _ _ _ _ | .iff _ _ _ _ _ _ | .br _ | .call _ | .ret => False
  | _ => True

private theorem targetStepWithTerminal_atomic_of_nonControl {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ}
    {store : Wasm.Store σ} {loc : Wasm.Locals} {w : Wasm.Instruction}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (hNonCtrl : IsNonControlWasmInst w) (n : Nat) :
    targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n
      ⟨store, .running loc (w :: rest), frames⟩ =
    if isAtomic w then
      match Wasm.execOne 1 mod store loc w env with
      | .Fallthrough nextStore nextLocals => .inr ⟨nextStore, .running nextLocals rest, frames⟩
      | .Trap trapStore _ => .inl (classifyTrap n trapStore)
      | _ => .inl (.goesWrong (trace store))
    else
      .inl (.goesWrong (trace store)) := by
  cases w with
  | block _ _ _ _ _ | loop _ _ _ _ _ | iff _ _ _ _ _ _ | br _ | call _ | ret => cases hNonCtrl
  | _ => rfl

private theorem simpleOp_facts
    {m : Fir.Wasm.Module} {f : Fir.Wasm.Function} {loopLbl : FVarId}
    {restart : List Fir.Wasm.Instruction} {labels₁ labels₂ : LabelContext}
    {localNames assigned needs : FVarNames} {op : Fir.Wasm.Instruction}
    (hSimple : IsNonLocalSimpleOp op) :
    (rewriteInstruction f loopLbl restart op).1 = op ∧
    FirTalos.instruction m f labels₁ op = FirTalos.instruction m f labels₂ op ∧
    (∀ w, FirTalos.instruction m f labels₁ op = .ok w → IsNonControlWasmInst w) ∧
    (op ≠ .unreachable →
      analyzeInstruction localNames assigned needs op = AssignmentFlow.mk (some assigned) [] needs) := by
  cases op <;> simp only [IsNonLocalSimpleOp] at hSimple
  all_goals refine ⟨by simp only [rewriteInstruction], by simp only [FirTalos.instruction], fun w hw => ?_, fun hNe => ?_⟩
  all_goals first
    | (simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hw; subst w; trivial)
    | (exact False.elim (hNe rfl))
    | simp only [analyzeInstruction]

private theorem step_nonLocalSimple {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {pre post : AdaptedModule} {env : Wasm.HostEnv σ}
    (align : AdaptedTailCallAlignment m res pre post)
    {fnIdx : Nat} {f : Fir.Wasm.Function} {rewritten : Bool}
    {preOuter postOuter postBody : Wasm.Program}
    {checkLabels : List LabelTarget} {adaptLabels : LabelContext}
    {curOuterPre curOuterPost : Wasm.Program}
    {store : Wasm.Store σ} {preLoc postLoc : Wasm.Locals}
    {op : Fir.Wasm.Instruction} {rest : List Fir.Wasm.Instruction}
    {wPre wPost : Wasm.Instruction} {restPre restPost : Wasm.Program}
    {curStack : OperandStack} {curAssigned curNeeds : FVarNames}
    {headFlow tailFlow exitFlow : Flow} {exitAnalyze : AssignmentFlow}
    {innerPre innerPost tailFrames outerPre outerPost : List StructuredWasmFrame}
    (hSimple : IsNonLocalSimpleOp op)
    (hFnAt : m.functions[fnIdx]? = some f)
    (hRewDef : rewritten = containsDirectSelfTailCall f f.body)
    (hPostBody : rewritten = true →
      FirTalos.instructions m f [some (freshLoopLabel f)]
        (rewriteInstructions f (freshLoopLabel f)
          (restartInstructions f (freshLoopLabel f)) f.body).1 = .ok postBody)
    (hAgree : LocalAgreement f rewritten curAssigned preLoc postLoc)
    (hStackLen : preLoc.values.length = curStack.length)
    (hRestFresh : rewritten = true → containsLabel (freshLoopLabel f) rest = false)
    (hAdOpPre : FirTalos.instruction m f adaptLabels op = .ok wPre)
    (hAdOpPost : FirTalos.instruction m f (postLabels f rewritten adaptLabels)
      (if rewritten then
        (rewriteInstruction f (freshLoopLabel f) (restartInstructions f (freshLoopLabel f)) op).1
       else op) = .ok wPost)
    (hAdRestPre : FirTalos.instructions m f adaptLabels rest = .ok restPre)
    (hAdRestPost : FirTalos.instructions m f (postLabels f rewritten adaptLabels)
      (postOps f rewritten rest) = .ok restPost)
    (hCheckOp : checkInstruction { validationContext m.checkIndex m f with labels := checkLabels }
      (some curStack) op = .ok headFlow)
    (hCheckRest : checkInstructions { validationContext m.checkIndex m f with labels := checkLabels }
      headFlow.fallthrough rest = .ok tailFlow)
    (hRestFlowSub : FlowSub tailFlow exitFlow)
    (hAnalyzeSub : AnalyzeSub
      (analyzeInstructions (functionLocalNames f) curAssigned curNeeds (op :: rest))
      exitAnalyze)
    (hInner : InnerFramesRel m f rewritten preOuter postOuter
      checkLabels adaptLabels curOuterPre curOuterPost
      exitFlow exitAnalyze innerPre innerPost)
    (hTail : TailFrameChain f tailFrames)
    (hTailUnrew : rewritten = false → tailFrames = [])
    (hOuter : CallStackRel m res f.results.size outerPre outerPost) :
    SimStepOutcome m res
      (targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env)
      (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
      classifyTrap
      ⟨store, .running preLoc ((wPre :: restPre) ++ curOuterPre),
        innerPre ++ tailFrames ++ outerPre⟩
      ⟨store, .running postLoc ((wPost :: restPost) ++ curOuterPost),
        innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩ := by
  let stepPre := targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env
  let stepPost := targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env
  obtain ⟨hRewId, hInstEq, hNonCtrlFn, hAnaSimple⟩ := simpleOp_facts (m := m) (f := f)
    (loopLbl := freshLoopLabel f) (restart := restartInstructions f (freshLoopLabel f))
    (labels₁ := adaptLabels) (labels₂ := postLabels f rewritten adaptLabels)
    (localNames := functionLocalNames f) (assigned := curAssigned) (needs := curNeeds)
    hSimple
  have hOpPostEq :
      (if rewritten then
        (rewriteInstruction f (freshLoopLabel f)
          (restartInstructions f (freshLoopLabel f)) op).1
       else op) = op := by
    cases rewritten <;> simp [hRewId]
  rw [hOpPostEq] at hAdOpPost
  rw [← hInstEq, hAdOpPre, Except.ok.injEq] at hAdOpPost
  subst wPost
  have hNonCtrl := hNonCtrlFn wPre hAdOpPre
  obtain ⟨_, hSame, hHeight⟩ := execOne_nonLocal_agree_and_height
    (env := env) (store := store) hSimple hAdOpPre hCheckOp align.memoryEq
    hAgree.valuesEq hStackLen
  have hStepPreEq := targetStepWithTerminal_atomic_of_nonControl (isAtomic := isAtomic)
    (trace := trace) (terminal := terminal) (classifyTrap := classifyTrap)
    (mod := pre.wasmModule) (env := env) (store := store) (loc := preLoc)
    (rest := restPre ++ curOuterPre) (frames := innerPre ++ tailFrames ++ outerPre)
    hNonCtrl
  have hStepPostEq := targetStepWithTerminal_atomic_of_nonControl (isAtomic := isAtomic)
    (trace := trace) (terminal := terminal) (classifyTrap := classifyTrap)
    (mod := post.wasmModule) (env := env) (store := store) (loc := postLoc)
    (rest := restPost ++ curOuterPost)
    (frames := innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost)
    hNonCtrl
  cases hAt : isAtomic wPre with
  | false =>
    exact .sameTerminal (.goesWrong (trace store))
      (fun n => by rw [List.cons_append, hStepPreEq n]; simp [hAt])
      (fun n => by rw [List.cons_append, hStepPostEq n]; simp [hAt])
  | true =>
    cases hExecPre : Wasm.execOne 1 pre.wasmModule store preLoc wPre env with
    | Fallthrough nextStore nextPre =>
      rw [hExecPre] at hSame
      cases hExecPost : Wasm.execOne 1 post.wasmModule store postLoc wPre env with
      | Fallthrough nextStorePost nextPost =>
        rw [hExecPost] at hSame
        rcases hSame with ⟨rfl, hPreLocEq, hPostLocEq⟩
        obtain ⟨stack', hFallEq, hNextLen⟩ := hHeight nextStore nextPre hExecPre
        have hNeUnreach : op ≠ .unreachable := by
          intro hU
          rw [hU] at hCheckOp
          simp [checkInstruction, pure, Except.pure] at hCheckOp
          subst headFlow
          simp at hFallEq
        have hAnaEq := hAnaSimple hNeUnreach
        have hRestAnalyzeSub : AnalyzeSub
            (analyzeInstructions (functionLocalNames f) curAssigned curNeeds rest)
            exitAnalyze := by
          have hEq : analyzeInstructions (functionLocalNames f) curAssigned curNeeds (op :: rest) =
              analyzeInstructions (functionLocalNames f) curAssigned curNeeds rest := by
            rw [analyzeInstructions]; simp [hAnaEq]
          rwa [← hEq]
        rw [hFallEq] at hCheckRest
        have hNewAgree : LocalAgreement f rewritten curAssigned nextPre nextPost := by
          rw [hPreLocEq, hPostLocEq]
          exact hAgree.withValues nextPre.values
        exact .advance
          (sPre' := ⟨nextStore, .running nextPre (restPre ++ curOuterPre),
            innerPre ++ tailFrames ++ outerPre⟩)
          (sPost' := ⟨nextStore, .running nextPost (restPost ++ curOuterPost),
            innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩)
          (SimAdvance.of_single (fun n => by rw [List.cons_append, hStepPreEq n]; simp only [hAt, ↓reduceIte, hExecPre]))
          (SimAdvance.of_single (fun n => by rw [List.cons_append, hStepPostEq n]; simp only [hAt, ↓reduceIte, hExecPost]))
          (.running hFnAt hRewDef hPostBody hNewAgree hNextLen hRestFresh
            hAdRestPre hAdRestPost hCheckRest hRestFlowSub hRestAnalyzeSub
            hInner hTail hTailUnrew hOuter)
      | _ => rw [hExecPost] at hSame; cases hSame
    | Trap trapStore msg =>
      rw [hExecPre] at hSame
      cases hExecPost : Wasm.execOne 1 post.wasmModule store postLoc wPre env with
      | Trap trapStorePost msgPost =>
        rw [hExecPost] at hSame
        rcases hSame with ⟨rfl, _⟩
        exact .bothTrap trapStore
          (fun n => by rw [List.cons_append, hStepPreEq n]; simp [hAt, hExecPre])
          (fun n => by rw [List.cons_append, hStepPostEq n]; simp [hAt, hExecPost])
      | _ => rw [hExecPost] at hSame; cases hSame
    | Invalid _ | OutOfFuel | Return _ _ | Break _ _ _ | ReturnCall _ _ _ | Throwing _ _ _ _ =>
      rw [hExecPre] at hSame
      cases hExecPost : Wasm.execOne 1 post.wasmModule store postLoc wPre env with
      | Fallthrough _ _ | Trap _ _ => rw [hExecPost] at hSame; cases hSame
      | Invalid _ | OutOfFuel | Return _ _ | Break _ _ _ | ReturnCall _ _ _ | Throwing _ _ _ _ =>
        exact .sameTerminal (.goesWrong (trace store))
          (fun n => by rw [List.cons_append, hStepPreEq n]; simp [hAt, hExecPre])
          (fun n => by rw [List.cons_append, hStepPostEq n]; simp [hAt, hExecPost])

private theorem localGet_needs_tracked {f : Fir.Wasm.Function}
    {curAssigned curNeeds : FVarNames} {x : FVarId} {rest : List Fir.Wasm.Instruction}
    {exitAnalyze : AssignmentFlow} {op : Fir.Wasm.Instruction}
    (hOp : op = .localGet x ∨ op = .localGetObject x)
    (hAnalyzeSub : AnalyzeSub
      (analyzeInstructions (functionLocalNames f) curAssigned curNeeds (op :: rest))
      exitAnalyze)
    (hExitNeeds : FVarSubset (AssignmentFlow.needsInitialization exitAnalyze)
      (localsNeedingInitialization f)) :
    isFunctionLocal (functionLocalNames f) x = true →
    containsFVar curAssigned x = true ∨ containsFVar (localsNeedingInitialization f) x = true := by
  intro hIsLoc
  by_cases hAss : containsFVar curAssigned x = true
  · exact Or.inl hAss
  · right
    have hAssF : containsFVar curAssigned x = false := Bool.eq_false_iff.mpr hAss
    have hOpNeeds : (AssignmentFlow.needsInitialization
        (analyzeInstruction (functionLocalNames f) curAssigned curNeeds op)).contains x.name = true := by
      rcases hOp with rfl | rfl <;>
        simp [analyzeInstruction, hIsLoc, hAssF, insertFVar, Std.HashSet.contains_insert]
    have hOpFall : AssignmentFlow.fallthrough
        (analyzeInstruction (functionLocalNames f) curAssigned curNeeds op) = some curAssigned := by
      rcases hOp with rfl | rfl <;>
        simp [analyzeInstruction, hIsLoc, hAssF]
    have hSeqNeeds : (AssignmentFlow.needsInitialization
        (analyzeInstructions (functionLocalNames f) curAssigned curNeeds (op :: rest))).contains x.name = true := by
      rw [analyzeInstructions]
      dsimp only
      rw [hOpFall]
      exact (analyzeInstructions_mono (functionLocalNames f) curAssigned _ rest).1 x.name hOpNeeds
    exact hExitNeeds x.name (hAnalyzeSub.2.2 x.name hSeqNeeds)

set_option maxHeartbeats 2400000 in
/-- Every `SimState`-related pair either terminates identically, traps with the
exact same `trapStore`, or advances via `SimAdvance` (`≥ 1` steps on BOTH sides)
to a next `SimState`-related pair. -/
theorem SimState.step {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {pre post : AdaptedModule} {env : Wasm.HostEnv σ}
    (align : AdaptedTailCallAlignment m res pre post)
    (hPreImports : pre.wasmModule.imports = m.imports.toList.map importDecl)
    (hHostArity : HostAritySound pre.wasmModule env)
    (hRestartAtomic : RestartInstructionsAtomic isAtomic m)
    {sPre sPost : StructuredWasmState σ}
    (hSim : SimState m res sPre sPost) :
    SimStepOutcome m res
      (targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env)
      (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
      classifyTrap sPre sPost := by
  let stepPre := targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env
  let stepPost := targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env
  cases hSim with
  -- =========================================================================
  -- Case 1: Both halted
  -- =========================================================================
  | halted store values =>
    exact .sameTerminal (terminal store values) (fun _ => rfl) (fun _ => rfl)
  -- =========================================================================
  -- Case 2: Both returning into synchronized `CallStackRel`
  -- =========================================================================
  | returning store values hOuter =>
    cases hOuter with
    | nil =>
      exact .advance
        (SimAdvance.of_single (fun _ => rfl))
        (SimAdvance.of_single (fun _ => rfl))
        (.halted store values)
    | @cons retArity fnIdx f rewritten preOuter postOuter postBody
        checkLabels adaptLabels curOuterPre curOuterPost
        callerRem preCallerLoc postCallerLoc restSrc restPre restPost
        remStack resultKinds callerAssigned callerNeeds
        restFlow exitFlow exitAnalyze innerPre innerPost tailFrames outerPre outerPost
        hFnAt hRewDef hPostBody hResLen hRemLen hAgree hRestFresh
        hAdaptRestPre hAdaptRestPost hRestCheck hFlowSub hAnalyzeSub
        hInner hTail hTailUnrew hOuterParent =>
      have hValsLen : (values.take values.length ++ callerRem).length =
          (remStack ++ resultKinds).length := by
        simp [List.take_of_length_le, hRemLen, hResLen, Nat.add_comm]
      exact .advance
        (SimAdvance.of_single (fun _ => rfl))
        (SimAdvance.of_single (fun _ => rfl))
        (.running hFnAt hRewDef hPostBody
          (hAgree.withValues (values.take values.length ++ callerRem))
          hValsLen hRestFresh hAdaptRestPre hAdaptRestPost hRestCheck
          hFlowSub hAnalyzeSub hInner hTail hTailUnrew hOuterParent)
  -- =========================================================================
  -- Case 3: Both running
  -- =========================================================================
  | @running fnIdx f rewritten preOuter postOuter postBody
      checkLabels adaptLabels curOuterPre curOuterPost
      store preLoc postLoc ops preProg postProg
      curStack curAssigned curNeeds curFlow exitFlow exitAnalyze
      innerPre innerPost tailFrames outerPre outerPost
      hFnAt hRewDef hPostBody hAgree hStackLen hOpsFresh
      hAdaptPre hAdaptPost hCheck hFlowSub hAnalyzeSub
      hInner hTail hTailUnrew hOuter =>
    have hMemF : f ∈ m.functions.toList := by simpa using Array.mem_of_getElem? hFnAt
    have hValF := validateFunction_ok_of_validateModule m f align.inputValid hMemF
    have hNodupF := localNamesNodup_of_validateFunction m f hValF
    cases ops with
    -- -----------------------------------------------------------------------
    -- Subcase 3a: `ops = []` (fallthrough of current block/loop/if/function)
    -- -----------------------------------------------------------------------
    | nil =>
      simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hAdaptPre
      subst preProg
      have hPostOpsNil : postOps f rewritten [] = [] := by
        cases rewritten <;> simp [postOps, rewriteInstructions]
      rw [hPostOpsNil] at hAdaptPost
      simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hAdaptPost
      subst postProg
      rw [checkInstructions_nil] at hCheck
      cases hCheck
      have hExitFall : exitFlow.fallthrough = some curStack := hFlowSub.1.symm
      have hAnalyzeNil : analyzeInstructions (functionLocalNames f) curAssigned curNeeds [] =
          AssignmentFlow.mk (some curAssigned) [] curNeeds := by
        simp [analyzeInstructions]
      rw [hAnalyzeNil] at hAnalyzeSub
      obtain ⟨exitA, hExitA, hSubExitA⟩ := hAnalyzeSub.1 curAssigned rfl
      cases hInner with
      | nil hBranches hResult hOuterFall hNeeds =>
        have hResLen : curStack.length = f.results.size := by
          simpa using stackMatches_length (hResult curStack hExitFall)
        have hValsResLen : preLoc.values.length = f.results.size := hStackLen.trans hResLen
        obtain ⟨hPreO, hPostO⟩ := hOuterFall (by simp [hExitFall])
        subst hPreO hPostO
        cases rewritten with
        | false =>
          have hTailNil : tailFrames = [] := hTailUnrew rfl
          subst hTailNil
          cases hOuter with
          | nil =>
            exact .advance
              (sPre' := ⟨store, .halted preLoc.values, []⟩)
              (sPost' := ⟨store, .halted preLoc.values, []⟩)
              (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
              (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal, postOptLoopFrame, hAgree.valuesEq]))
              (.halted store preLoc.values)
          | @cons _ cFnIdx cf cRew cPreO cPostO cPostBody cCL cAL cCurOPre cCurOPost
              cRem cPreLoc cPostLoc cRestSrc cRestPre cRestPost cRemStack cResKinds
              cAss cNeeds cRestFlow cExitFlow cExitA cInPre cInPost cTail cOutPre cOutPost
              hCFn hCRew hCPB hCResLen hCRemLen hCAgree hCRestFresh hCAdPre hCAdPost
              hCRestCheck hCFSub hCASub hCInner hCTail hCTailU hCOut =>
            have hNewValsLen : (preLoc.values.take f.results.size ++ cRem).length =
                (cRemStack ++ cResKinds).length := by
              simp [List.take_of_length_le (Nat.le_of_eq hValsResLen), hValsResLen, hCRemLen,
                hCResLen, Nat.add_comm]
            exact .advance
              (sPre' := ⟨store, .running { cPreLoc with values := preLoc.values.take f.results.size ++ cRem }
                (cRestPre ++ cCurOPre), cInPre ++ cTail ++ cOutPre⟩)
              (sPost' := ⟨store, .running { cPostLoc with values := preLoc.values.take f.results.size ++ cRem }
                (cRestPost ++ cCurOPost), cInPost ++ postOptLoopFrame res cf cRew cPostBody ++ cOutPost⟩)
              (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
              (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal, postOptLoopFrame, hAgree.valuesEq]))
              (.running hCFn hCRew hCPB
                (hCAgree.withValues (preLoc.values.take f.results.size ++ cRem))
                hNewValsLen hCRestFresh hCAdPre hCAdPost hCRestCheck hCFSub hCASub
                hCInner hCTail hCTailU hCOut)
        | true =>
          -- `post` executes `[.ret]` then `returnLoop`, reaching `.returning preLoc.values` with `outerPost`!
          have hPostSteps : SilentSteps stepPost 2
              ⟨store, .running postLoc [.ret],
                postOptLoopFrame res f true postBody ++ outerPost⟩
              ⟨store, .returning preLoc.values, outerPost⟩ := by
            rw [hAgree.valuesEq]
            exact SilentSteps.succ (fun _ => rfl) rfl
              (SilentSteps.single (fun _ => by simp [stepPost, postOptLoopFrame, targetStepWithTerminal]) rfl)
          cases hTail with
          | nil =>
            -- `pre` has `tailFrames = []`; finish one more step on both sides!
            cases hOuter with
            | nil =>
              have hPostHalt : SilentSteps stepPost 3
                  ⟨store, .running postLoc [.ret],
                    postOptLoopFrame res f true postBody ++ []⟩
                  ⟨store, .halted preLoc.values, []⟩ :=
                hPostSteps.trans (SilentSteps.single (fun _ => rfl) rfl)
              exact .advance
                (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
                (SimAdvance.of_silent hPostHalt (by omega))
                (.halted store preLoc.values)
            | @cons _ cFnIdx cf cRew cPreO cPostO cPostBody cCL cAL cCurOPre cCurOPost
                cRem cPreLoc cPostLoc cRestSrc cRestPre cRestPost cRemStack cResKinds
                cAss cNeeds cRestFlow cExitFlow cExitA cInPre cInPost cTail cOutPre cOutPost
                hCFn hCRew hCPB hCResLen hCRemLen hCAgree hCRestFresh hCAdPre hCAdPost
                hCRestCheck hCFSub hCASub hCInner hCTail hCTailU hCOut =>
              have hPostRet : SilentSteps stepPost 3
                  ⟨store, .running postLoc [.ret],
                    postOptLoopFrame res f true postBody ++
                      (.call f.results.size cRem cPostLoc (cRestPost ++ cCurOPost) ::
                        (cInPost ++ postOptLoopFrame res cf cRew cPostBody ++ cOutPost))⟩
                  ⟨store, .running { cPostLoc with values := preLoc.values.take f.results.size ++ cRem }
                    (cRestPost ++ cCurOPost),
                    cInPost ++ postOptLoopFrame res cf cRew cPostBody ++ cOutPost⟩ :=
                hPostSteps.trans (SilentSteps.single (fun _ => rfl) rfl)
              have hNewValsLen : (preLoc.values.take f.results.size ++ cRem).length =
                  (cRemStack ++ cResKinds).length := by
                simp [List.take_of_length_le (Nat.le_of_eq hValsResLen), hValsResLen, hCRemLen,
                  hCResLen, Nat.add_comm]
              exact .advance
                (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
                (SimAdvance.of_silent hPostRet (by omega))
                (.running hCFn hCRew hCPB
                  (hCAgree.withValues (preLoc.values.take f.results.size ++ cRem))
                  hNewValsLen hCRestFresh hCAdPre hCAdPost hCRestCheck hCFSub hCASub
                  hCInner hCTail hCTailU hCOut)
          | @cons callerLocals tRest savedCtrl tTail hTPLen hTLLen hTRest hTCtrl hTTail =>
            -- `pre` falls through into the first compressed tail frame, then unwinds `savedCtrl ++ tTail`!
            have hTake : preLoc.values.take f.results.size ++ [] = preLoc.values := by
              simp [List.take_of_length_le (Nat.le_of_eq hValsResLen)]
            have hLeave1 : ∀ n, stepPre n
                ⟨store, .running preLoc [],
                  .call f.results.size [] callerLocals tRest :: (savedCtrl ++ (tTail ++ outerPre))⟩ =
                .inr ⟨store, .running { callerLocals with values := preLoc.values } tRest,
                  savedCtrl ++ (tTail ++ outerPre)⟩ := by
              intro n; simp [stepPre, targetStepWithTerminal, hTake]
            have hRetFromFirst : ∃ k1, SilentSteps stepPre k1
                ⟨store, .running { callerLocals with values := preLoc.values } tRest,
                  savedCtrl ++ (tTail ++ outerPre)⟩
                ⟨store, .returning preLoc.values, savedCtrl ++ (tTail ++ outerPre)⟩ := by
              cases hTRest with
              | direct extraTail =>
                exact ⟨1, SilentSteps.single (fun _ => rfl) rfl⟩
              | @roundTrip slot extraTail hRes1 hSlot =>
                cases hVs : preLoc.values with
                | nil => rw [hVs] at hValsResLen; simp [hRes1] at hValsResLen
                | cons v vs =>
                  cases vs with
                  | cons _ _ => rw [hVs] at hValsResLen; simp [hRes1] at hValsResLen
                  | nil =>
                    have hSetEx : ∃ loc', ({ callerLocals with values := [] } : Wasm.Locals).set? slot v = some loc' := by
                      by_cases h1 : slot < callerLocals.params.length
                      · exact ⟨{ callerLocals with params := callerLocals.params.set slot v, values := [] },
                          by simp [Wasm.Locals.set?, h1]⟩
                      · have h2 : slot < callerLocals.params.length + callerLocals.locals.length := by omega
                        exact ⟨{ callerLocals with locals := callerLocals.locals.set (slot - callerLocals.params.length) v, values := [] },
                          by simp [Wasm.Locals.set?, h1, h2]⟩
                    obtain ⟨loc', hSet⟩ := hSetEx
                    have hLocVals : loc'.values = [] := by
                      by_cases h1 : slot < callerLocals.params.length
                      · simp only [Wasm.Locals.set?, h1, ↓reduceIte, Option.some.injEq] at hSet
                        subst loc'; rfl
                      · have h2 : slot < callerLocals.params.length + callerLocals.locals.length := by omega
                        simp only [Wasm.Locals.set?, h1, h2, ↓reduceIte, Option.some.injEq] at hSet
                        subst loc'; rfl
                    have hS1 := targetStepWithTerminal_localSet (isAtomic := isAtomic)
                      (trace := trace) (terminal := terminal) (classifyTrap := classifyTrap)
                      (mod := pre.wasmModule) (env := env) (store := store)
                      (loc := { callerLocals with values := [v] }) (idx := slot) (v := v) (vs := [])
                      (rest := .localGet slot :: .ret :: extraTail)
                      (frames := savedCtrl ++ (tTail ++ outerPre))
                      (hRestartAtomic.2.1 slot) rfl hSet
                    have hS2 := targetStepWithTerminal_localGet (isAtomic := isAtomic)
                      (trace := trace) (terminal := terminal) (classifyTrap := classifyTrap)
                      (mod := pre.wasmModule) (env := env) (store := store)
                      (loc := loc') (idx := slot) (v := v) (rest := .ret :: extraTail)
                      (frames := savedCtrl ++ (tTail ++ outerPre))
                      (hRestartAtomic.1 slot) (locals_set_get_eq hSet)
                    have hS3 : ∀ n, stepPre n
                        ⟨store, .running { loc' with values := v :: loc'.values } (.ret :: extraTail),
                          savedCtrl ++ (tTail ++ outerPre)⟩ =
                        .inr ⟨store, .returning [v], savedCtrl ++ (tTail ++ outerPre)⟩ := by
                      intro n; simp [stepPre, targetStepWithTerminal, hLocVals]
                    exact ⟨3, (SilentSteps.single hS1 rfl).trans
                      ((SilentSteps.single hS2 rfl).trans (SilentSteps.single hS3 rfl))⟩
            obtain ⟨k1, hSRet1⟩ := hRetFromFirst
            have hSCtrl := unwind_control_return (isAtomic := isAtomic) (trace := trace)
              (terminal := terminal) (classifyTrap := classifyTrap)
              (mod := pre.wasmModule) (env := env) store preLoc.values savedCtrl
              (tTail ++ outerPre) hTCtrl
            obtain ⟨kTail, hSTail⟩ := unwind_tailFrameChain hRestartAtomic.1 hRestartAtomic.2.1
              hTTail store preLoc.values hValsResLen outerPre
            have hPreAll : SilentSteps stepPre (1 + k1 + savedCtrl.length + kTail)
                ⟨store, .running preLoc [],
                  (.call f.results.size [] callerLocals tRest :: (savedCtrl ++ tTail)) ++ outerPre⟩
                ⟨store, .returning preLoc.values, outerPre⟩ := by
              have h := ((SilentSteps.single hLeave1 rfl).trans hSRet1).trans
                (hSCtrl.trans hSTail)
              simpa [List.cons_append, List.append_assoc, Nat.add_assoc] using h
            exact .advance
              (SimAdvance.of_silent hPreAll (by omega))
              (SimAdvance.of_silent hPostSteps (by omega))
              (.returning store preLoc.values (by rwa [hValsResLen]))
      -- Fallthrough out of `.block` frame
      | @block cCL cAL pOPre pOPost label body restSrc restPre restPost
          entryStack belowStack entryAssigned entryNeeds blkFlow bodyFlow restFlow parentFlow
          bodyAnalyze parentAnalyze framesPre framesPost
          hBelowLen hLabelFresh hRestFresh hAdaptRestPre hAdaptRestPost
          hBlkCheck hBodyCheck hRestCheck hPFlowSub hBodyAnalyze hPAnalyzeSub hParent =>
        have hBlkFall : blkFlow.fallthrough = some entryStack := by
          unfold checkInstruction at hBlkCheck
          simp only [hBodyCheck, hExitFall, Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hBlkCheck
          split at hBlkCheck
          · cases hBlkCheck; simp
          · simp at hBlkCheck
        obtain ⟨afterA, hExitFold, hSubExit⟩ := exits_foldl_subset.1 exitA hExitA
        have hBlkAnalyzeFall :
            AssignmentFlow.fallthrough
              (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.block label body)) =
            some afterA := by
          simp only [analyzeInstruction, hBodyAnalyze]
          exact hExitFold
        have hRestAnalyzeSub :
            AnalyzeSub
              (analyzeInstructions (functionLocalNames f) afterA
                (AssignmentFlow.needsInitialization exitAnalyze) restSrc)
              parentAnalyze := by
          have hStep : AnalyzeSub
              (analyzeInstructions (functionLocalNames f) afterA
                (AssignmentFlow.needsInitialization exitAnalyze) restSrc)
              (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds
                (.block label body :: restSrc)) := by
            rw [analyzeInstructions]; dsimp only; simp only [hBlkAnalyzeFall]
            have hNEq : AssignmentFlow.needsInitialization
                (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.block label body)) =
                AssignmentFlow.needsInitialization exitAnalyze := by
              simp [analyzeInstruction, hBodyAnalyze]
            rw [hNEq]
            exact ⟨fun a ha => ⟨a, ha, FVarSubset.refl a⟩,
              fun l a hm => List.mem_append_right _ hm, FVarSubset.refl _⟩
          exact hStep.trans hPAnalyzeSub
        have hRestFlowSub : FlowSub restFlow parentFlow :=
          FlowSub.trans (b := ⟨restFlow.fallthrough, blkFlow.branches ++ restFlow.branches⟩)
            ⟨rfl, fun b hb => List.mem_append_right _ hb⟩ hPFlowSub
        rw [hBlkFall] at hRestCheck
        exact .advance
          (sPre' := ⟨store, .running { preLoc with values := belowStack } (restPre ++ pOPre),
            framesPre ++ tailFrames ++ outerPre⟩)
          (sPost' := ⟨store, .running { postLoc with values := belowStack } (restPost ++ pOPost),
            framesPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩)
          (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
          (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
          (.running hFnAt hRewDef hPostBody
            ((hAgree.withValues belowStack).weaken (hSubExit.trans hSubExitA))
            hBelowLen hRestFresh hAdaptRestPre hAdaptRestPost hRestCheck
            hRestFlowSub hRestAnalyzeSub hParent hTail hTailUnrew hOuter)
      -- Fallthrough out of `.loop` frame
      | @loop cCL cAL pOPre pOPost label body restSrc bodyPre bodyPost restPre restPost
          entryStack belowStack entryAssigned entryNeeds loopFlow bodyFlow restFlow parentFlow
          bodyAnalyze parentAnalyze framesPre framesPost
          hBelowLen hLabelFresh hBodyFresh hRestFresh hAdaptBodyPre hAdaptBodyPost
          hAdaptRestPre hAdaptRestPost hLoopCheck hBodyCheck hRestCheck hPFlowSub
          hBodyAnalyze hPAnalyzeSub hParent =>
        have hLoopFall : loopFlow.fallthrough = some entryStack := by
          unfold checkInstruction at hLoopCheck
          simp only [hBodyCheck, hExitFall, Bind.bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hLoopCheck
          split at hLoopCheck
          · cases hLoopCheck; rfl
          · simp at hLoopCheck
        have hLoopAnalyzeFall :
            AssignmentFlow.fallthrough
              (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.loop label body)) =
            some exitA := by
          simp only [analyzeInstruction, hBodyAnalyze, hExitA]
        have hRestAnalyzeSub :
            AnalyzeSub
              (analyzeInstructions (functionLocalNames f) exitA
                (AssignmentFlow.needsInitialization exitAnalyze) restSrc)
              parentAnalyze := by
          have hStep : AnalyzeSub
              (analyzeInstructions (functionLocalNames f) exitA
                (AssignmentFlow.needsInitialization exitAnalyze) restSrc)
              (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds
                (.loop label body :: restSrc)) := by
            rw [analyzeInstructions]; dsimp only; simp only [hLoopAnalyzeFall]
            have hNEq : AssignmentFlow.needsInitialization
                (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds (.loop label body)) =
                AssignmentFlow.needsInitialization exitAnalyze := by
              simp [analyzeInstruction, hBodyAnalyze]
            rw [hNEq]
            exact ⟨fun a ha => ⟨a, ha, FVarSubset.refl a⟩,
              fun l a hm => List.mem_append_right _ hm, FVarSubset.refl _⟩
          exact hStep.trans hPAnalyzeSub
        have hRestFlowSub : FlowSub restFlow parentFlow :=
          FlowSub.trans (b := ⟨restFlow.fallthrough, loopFlow.branches ++ restFlow.branches⟩)
            ⟨rfl, fun b hb => List.mem_append_right _ hb⟩ hPFlowSub
        rw [hLoopFall] at hRestCheck
        exact .advance
          (sPre' := ⟨store, .running { preLoc with values := belowStack } (restPre ++ pOPre),
            framesPre ++ tailFrames ++ outerPre⟩)
          (sPost' := ⟨store, .running { postLoc with values := belowStack } (restPost ++ pOPost),
            framesPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩)
          (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
          (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
          (.running hFnAt hRewDef hPostBody
            ((hAgree.withValues belowStack).weaken hSubExitA)
            hBelowLen hRestFresh hAdaptRestPre hAdaptRestPost hRestCheck
            hRestFlowSub hRestAnalyzeSub hParent hTail hTailUnrew hOuter)
      -- Fallthrough out of `.ifElse` frame
      | @ifElse cCL cAL pOPre pOPost thenBody elseBody restSrc restPre restPost
          entryStack branchInput belowStack entryAssigned entryNeeds ifFlow armFlow restFlow parentFlow
          armAnalyze parentAnalyze framesPre framesPost
          hBelowLen hRestFresh hAdaptRestPre hAdaptRestPost hIfCheck hArmFall hArmBranches
          hArmAnalyzeFall hArmAnalyzeBranches hArmAnalyzeNeeds hRestCheck hPFlowSub
          hPAnalyzeSub hParent =>
        obtain ⟨ifStack, hIfFall, hIfLen⟩ := hArmFall curStack hExitFall
        obtain ⟨afterA, hIfAnalyzeFall, hSubAfter⟩ := hArmAnalyzeFall exitA hExitA
        have hRestAnalyzeSub :
            AnalyzeSub
              (analyzeInstructions (functionLocalNames f) afterA
                (AssignmentFlow.needsInitialization
                  (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds
                    (.ifElse thenBody elseBody))) restSrc)
              parentAnalyze := by
          have hStep : AnalyzeSub
              (analyzeInstructions (functionLocalNames f) afterA
                (AssignmentFlow.needsInitialization
                  (analyzeInstruction (functionLocalNames f) entryAssigned entryNeeds
                    (.ifElse thenBody elseBody))) restSrc)
              (analyzeInstructions (functionLocalNames f) entryAssigned entryNeeds
                (.ifElse thenBody elseBody :: restSrc)) := by
            rw [analyzeInstructions]; dsimp only; simp only [hIfAnalyzeFall]
            exact ⟨fun a ha => ⟨a, ha, FVarSubset.refl a⟩,
              fun l a hm => List.mem_append_right _ hm, FVarSubset.refl _⟩
          exact hStep.trans hPAnalyzeSub
        have hRestFlowSub : FlowSub restFlow parentFlow :=
          FlowSub.trans (b := ⟨restFlow.fallthrough, ifFlow.branches ++ restFlow.branches⟩)
            ⟨rfl, fun b hb => List.mem_append_right _ hb⟩ hPFlowSub
        rw [hIfFall] at hRestCheck
        exact .advance
          (sPre' := ⟨store, .running { preLoc with values := belowStack } (restPre ++ pOPre),
            framesPre ++ tailFrames ++ outerPre⟩)
          (sPost' := ⟨store, .running { postLoc with values := belowStack } (restPost ++ pOPost),
            framesPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩)
          (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
          (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
          (.running hFnAt hRewDef hPostBody
            ((hAgree.withValues belowStack).weaken (hSubAfter.trans hSubExitA))
            (hBelowLen.trans hIfLen.symm) hRestFresh hAdaptRestPre hAdaptRestPost hRestCheck
            hRestFlowSub hRestAnalyzeSub hParent hTail hTailUnrew hOuter)
    -- -----------------------------------------------------------------------
    -- Subcase 3b: `ops = op :: rest`
    -- -----------------------------------------------------------------------
    | cons op rest =>
      -- Check the TWO rewritten direct self-tail-call patterns first!
      by_cases hTailPat1 : rewritten = true ∧ ∃ callee,
          op :: rest = [.call (.declaration callee), .ret] ∧ (callee == f.name) = true
      · -- Case 3b.1: Direct self-tail-call Pattern 1: `[.call (.declaration f.name), .ret]`
        obtain ⟨rfl, callee, hEqOps, hCalleeEq⟩ := hTailPat1
        have hCalleeName : callee = f.name := beq_iff_eq.mp hCalleeEq
        subst hCalleeName
        rw [hEqOps] at hAdaptPre hAdaptPost hCheck
        obtain ⟨_, _, hCallSelf⟩ := callIndex_self_of_validateModule align.inputValid hFnAt
        have hAdaptPreEq : preProg = [.call (m.imports.size + fnIdx), .ret] := by
          simp only [FirTalos.instructions, FirTalos.instruction, hCallSelf,
            Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdaptPre
          exact hAdaptPre.symm
        have hSelfSig : CheckContext.callSignature?
            { validationContext m.checkIndex m f with labels := checkLabels }
            (.declaration f.name) = some f.signature := by
          change m.checkIndex.callSignature? (.declaration f.name) = some f.signature
          rw [checkIndex_callSignature?_eq]
          exact self_callSignature_of_validateModule align.inputValid hFnAt
        have hMatches := (tailArguments hSelfSig rfl (retHeight _) hCheck).2 curStack rfl
        have hArgsLen : preLoc.values.length = f.params.size := by
          have hl := stackMatches_length hMatches
          simp only [List.length_map, Array.length_toList] at hl
          exact hStackLen.trans hl
        have hPostOpsEq : postOps f true [.call (.declaration f.name), .ret] =
            restartInstructions f (freshLoopLabel f) := by
          simp only [postOps, ↓reduceIte]
          rw [rewriteInstructions.eq_def]
          simp
        rw [hPostOpsEq] at hAdaptPost
        have hRestartOk := instructions_restartInstructions m f adaptLabels (freshLoopLabel f)
          hNodupF hInner.label_fresh
        simp only [postLabels, ↓reduceIte] at hAdaptPost
        rw [hRestartOk, Except.ok.injEq] at hAdaptPost
        exact tail_restart_step align hPreImports hRestartAtomic hFnAt hRewDef.symm
          (hPostBody rfl) hAgree hArgsLen
          (by rw [hAdaptPreEq]; rfl) (TailReturnRest.direct curOuterPre)
          hAdaptPost.symm hInner hTail hOuter
      · by_cases hTailPat2 : rewritten = true ∧ ∃ callee resId retId,
            op :: rest = [.call (.declaration callee), .localSet resId, .localGet retId, .ret] ∧
            ((callee == f.name && tcSameFVar resId retId) && (f.results.size == 1)) = true
        · -- Case 3b.2: Direct self-tail-call Pattern 2:
          -- `[.call (.declaration f.name), .localSet resId, .localGet retId, .ret]`
          obtain ⟨rfl, callee, resId, retId, hEqOps, hCond⟩ := hTailPat2
          have hCond1 : ((callee == f.name && tcSameFVar resId retId) = true) ∧
              ((f.results.size == 1) = true) := Bool.and_eq_true_iff.mp hCond
          have hCond2 : ((callee == f.name) = true) ∧ (tcSameFVar resId retId = true) :=
            Bool.and_eq_true_iff.mp hCond1.1
          have hCalleeName : callee = f.name := beq_iff_eq.mp hCond2.1
          have hRes1 : f.results.size = 1 := beq_iff_eq.mp hCond1.2
          have hSameId : resId = retId := by
            have hNameEq : resId.name = retId.name := beq_iff_eq.mp hCond2.2
            cases resId; cases retId; cases hNameEq; rfl
          subst hCalleeName hSameId
          rw [hEqOps] at hAdaptPre hAdaptPost hCheck
          obtain ⟨_, _, hCallSelf⟩ := callIndex_self_of_validateModule align.inputValid hFnAt
          -- Extract slot of `resId` from `hAdaptPre`
          obtain ⟨w0, r0, hA0, hR0, hP0⟩ := instructions_cons_split hAdaptPre
          obtain ⟨w1, r1, hA1, hR1, hP1⟩ := instructions_cons_split hR0
          obtain ⟨w2, r2, hA2, hR2, hP2⟩ := instructions_cons_split hR1
          obtain ⟨w3, r3, hA3, hR3, hP3⟩ := instructions_cons_split hR2
          simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hR3
          subst r3
          simp only [FirTalos.instruction, hCallSelf, pure, Except.pure, Except.ok.injEq] at hA0 hA3
          subst w0 w3
          simp only [FirTalos.instruction] at hA1 hA2
          cases hSlot : findFVar? (f.params.toList ++ f.locals.toList) resId with
          | none => simp [hSlot, throw, throwThe, MonadExceptOf.throw] at hA1
          | some slot =>
            simp only [hSlot, pure, Except.pure, Except.ok.injEq] at hA1 hA2
            subst w1 w2
            have hSlotLt : slot < f.params.size + f.locals.size := by
              obtain ⟨_, hAt, _⟩ := findFVar?_eq_some_inv hSlot
              have hl := (List.getElem?_eq_some_iff.mp hAt).1
              simpa using hl
            have hSelfSig : CheckContext.callSignature?
                { validationContext m.checkIndex m f with labels := checkLabels }
                (.declaration f.name) = some f.signature := by
              change m.checkIndex.callSignature? (.declaration f.name) = some f.signature
              rw [checkIndex_callSignature?_eq]
              exact self_callSignature_of_validateModule align.inputValid hFnAt
            have hMatches := (tailArguments hSelfSig rfl (roundTripHeight _ resId) hCheck).2 curStack rfl
            have hArgsLen : preLoc.values.length = f.params.size := by
              have hl := stackMatches_length hMatches
              simp only [List.length_map, Array.length_toList] at hl
              exact hStackLen.trans hl
            have hPostOpsEq :
                postOps f true [.call (.declaration f.name), .localSet resId, .localGet resId, .ret] =
                restartInstructions f (freshLoopLabel f) := by
              simp only [postOps, ↓reduceIte]
              rw [rewriteInstructions.eq_def]
              have hSelfSame : tcSameFVar resId resId = true := by simp [tcSameFVar_def]
              simp [hSelfSame, hRes1]
            rw [hPostOpsEq] at hAdaptPost
            have hRestartOk := instructions_restartInstructions m f adaptLabels (freshLoopLabel f)
              hNodupF hInner.label_fresh
            simp only [postLabels, ↓reduceIte] at hAdaptPost
            rw [hRestartOk, Except.ok.injEq] at hAdaptPost
            exact tail_restart_step align hPreImports hRestartAtomic hFnAt hRewDef.symm
              (hPostBody rfl) hAgree hArgsLen
              (by rw [hP0, hP1, hP2, hP3]; rfl)
              (TailReturnRest.roundTrip slot curOuterPre hRes1 hSlotLt)
              hAdaptPost.symm hInner hTail hOuter
        · -- Case 3b.3: Non-tail `op :: rest`
          rw [postOps_cons_nonTail hTailPat1 hTailPat2] at hAdaptPost
          obtain ⟨wPre, restPre, hAdOpPre, hAdRestPre, hProgPre⟩ := instructions_cons_split hAdaptPre
          obtain ⟨wPost, restPost, hAdOpPost, hAdRestPost, hProgPost⟩ := instructions_cons_split hAdaptPost
          subst preProg postProg
          obtain ⟨headFlow, tailFlow, hCheckOp, hCheckRest, hCurFlowEq⟩ :=
            checkInstructions_cons_split hCheck
          subst hCurFlowEq
          have hRestFresh : rewritten = true → containsLabel (freshLoopLabel f) rest = false :=
            fun hR => (containsLabel_cons_split (hOpsFresh hR)).2
          have hRestFlowSub : FlowSub tailFlow exitFlow :=
            FlowSub.trans (b := ⟨tailFlow.fallthrough, headFlow.branches ++ tailFlow.branches⟩)
              ⟨rfl, fun b hb => List.mem_append_right _ hb⟩ hFlowSub
          cases hOpCase : op with
          -- ...................................................................
          -- Structured block
          -- ...................................................................
          | block label body =>
            subst hOpCase
            have hOpPostEq :
                (if rewritten then
                  (rewriteInstruction f (freshLoopLabel f)
                    (restartInstructions f (freshLoopLabel f)) (.block label body)).1
                 else .block label body) =
                .block label (postOps f rewritten body) := by
              cases rewritten <;> simp [postOps, rewriteInstruction]
            rw [hOpPostEq] at hAdOpPost
            simp only [FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] at hAdOpPre hAdOpPost
            cases hBPre : FirTalos.instructions m f (some label :: adaptLabels) body with
            | error _ => simp [hBPre] at hAdOpPre
            | ok bodyPre =>
              rw [hBPre] at hAdOpPre; cases hAdOpPre
              cases hBPost : FirTalos.instructions m f
                  (some label :: postLabels f rewritten adaptLabels)
                  (postOps f rewritten body) with
              | error _ => simp [hBPost] at hAdOpPost
              | ok bodyPost =>
                rw [hBPost] at hAdOpPost; cases hAdOpPost
                -- Extract `bodyFlow` from `hCheckOp`
                cases hBodyCk : checkInstructions
                    { validationContext m.checkIndex m f with
                      labels := { fvarId := label, stack? := some curStack } :: checkLabels }
                    (some curStack) body with
                | error _ =>
                  simp [checkInstruction, hBodyCk, Bind.bind, Except.bind] at hCheckOp
                | ok bodyFlow =>
                  have hLblFresh : rewritten = true → label.name ≠ (freshLoopLabel f).name :=
                    fun hR => (containsLabel_block_split (hOpsFresh hR)).1
                  have hBodyFresh : rewritten = true →
                      containsLabel (freshLoopLabel f) body = false :=
                    fun hR => (containsLabel_block_split (hOpsFresh hR)).2.1
                  have hPostLabelsCons :
                      postLabels f rewritten (some label :: adaptLabels) =
                      some label :: postLabels f rewritten adaptLabels := rfl
                  have hNewInner := InnerFramesRel.block hStackLen hLblFresh hRestFresh
                    hAdRestPre hAdRestPost hCheckOp hBodyCk hCheckRest hFlowSub rfl
                    hAnalyzeSub hInner
                  refine .advance
                    (sPre' := ⟨store, .running preLoc (bodyPre ++ []),
                      (.label 0 preLoc.values (restPre ++ curOuterPre) :: innerPre) ++ tailFrames ++ outerPre⟩)
                    (sPost' := ⟨store, .running postLoc (bodyPost ++ []),
                      (.label 0 preLoc.values (restPost ++ curOuterPost) :: innerPost) ++
                        postOptLoopFrame res f rewritten postBody ++ outerPost⟩)
                    (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
                    (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal, hAgree.valuesEq]))
                    ?_
                  exact SimState.running (σ := σ) (m := m) (res := res)
                    hFnAt hRewDef hPostBody hAgree hStackLen hBodyFresh hBPre
                    (by rw [hPostLabelsCons]; exact hBPost)
                    hBodyCk (FlowSub.refl _) (AnalyzeSub.refl _) hNewInner
                    hTail hTailUnrew hOuter
          -- ...................................................................
          -- Structured loop
          -- ...................................................................
          | loop label body =>
            subst hOpCase
            have hOpPostEq :
                (if rewritten then
                  (rewriteInstruction f (freshLoopLabel f)
                    (restartInstructions f (freshLoopLabel f)) (.loop label body)).1
                 else .loop label body) =
                .loop label (postOps f rewritten body) := by
              cases rewritten <;> simp [postOps, rewriteInstruction]
            rw [hOpPostEq] at hAdOpPost
            simp only [FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] at hAdOpPre hAdOpPost
            cases hBPre : FirTalos.instructions m f (some label :: adaptLabels) body with
            | error _ => simp [hBPre] at hAdOpPre
            | ok bodyPre =>
              rw [hBPre] at hAdOpPre; cases hAdOpPre
              cases hBPost : FirTalos.instructions m f
                  (some label :: postLabels f rewritten adaptLabels)
                  (postOps f rewritten body) with
              | error _ => simp [hBPost] at hAdOpPost
              | ok bodyPost =>
                rw [hBPost] at hAdOpPost; cases hAdOpPost
                cases hBodyCk : checkInstructions
                    { validationContext m.checkIndex m f with
                      labels := { fvarId := label, stack? := some curStack } :: checkLabels }
                    (some curStack) body with
                | error _ =>
                  simp [checkInstruction, hBodyCk, Bind.bind, Except.bind] at hCheckOp
                | ok bodyFlow =>
                  have hLblFresh : rewritten = true → label.name ≠ (freshLoopLabel f).name :=
                    fun hR => (containsLabel_loop_split (hOpsFresh hR)).1
                  have hBodyFresh : rewritten = true →
                      containsLabel (freshLoopLabel f) body = false :=
                    fun hR => (containsLabel_loop_split (hOpsFresh hR)).2.1
                  have hPostLabelsCons :
                      postLabels f rewritten (some label :: adaptLabels) =
                      some label :: postLabels f rewritten adaptLabels := rfl
                  have hNewInner := InnerFramesRel.loop hStackLen hLblFresh hBodyFresh hRestFresh
                    hBPre (by rw [hPostLabelsCons]; exact hBPost)
                    hAdRestPre hAdRestPost hCheckOp hBodyCk hCheckRest hFlowSub rfl
                    hAnalyzeSub hInner
                  refine .advance
                    (sPre' := ⟨store, .running preLoc (bodyPre ++ []),
                      (.loop 0 0 preLoc.values bodyPre (restPre ++ curOuterPre) :: innerPre) ++ tailFrames ++ outerPre⟩)
                    (sPost' := ⟨store, .running postLoc (bodyPost ++ []),
                      (.loop 0 0 preLoc.values bodyPost (restPost ++ curOuterPost) :: innerPost) ++
                        postOptLoopFrame res f rewritten postBody ++ outerPost⟩)
                    (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal]))
                    (SimAdvance.of_single (fun _ => by simp [targetStepWithTerminal, hAgree.valuesEq]))
                    ?_
                  exact SimState.running (σ := σ) (m := m) (res := res)
                    hFnAt hRewDef hPostBody hAgree hStackLen hBodyFresh hBPre
                    (by rw [hPostLabelsCons]; exact hBPost)
                    hBodyCk (FlowSub.refl _) (AnalyzeSub.refl _) hNewInner
                    hTail hTailUnrew hOuter
          -- ...................................................................
          -- Structured ifElse
          -- ...................................................................
          | ifElse thenBody elseBody =>
            subst hOpCase
            have hOpPostEq :
                (if rewritten then
                  (rewriteInstruction f (freshLoopLabel f)
                    (restartInstructions f (freshLoopLabel f)) (.ifElse thenBody elseBody)).1
                 else .ifElse thenBody elseBody) =
                .ifElse (postOps f rewritten thenBody) (postOps f rewritten elseBody) := by
              cases rewritten <;> simp [postOps, rewriteInstruction]
            rw [hOpPostEq] at hAdOpPost
            simp only [FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] at hAdOpPre hAdOpPost
            cases hTPre : FirTalos.instructions m f (none :: adaptLabels) thenBody with
            | error _ => simp [hTPre] at hAdOpPre
            | ok thenPre =>
              rw [hTPre] at hAdOpPre
              cases hEPre : FirTalos.instructions m f (none :: adaptLabels) elseBody with
              | error _ => simp [hEPre] at hAdOpPre
              | ok elsePre =>
                rw [hEPre] at hAdOpPre; cases hAdOpPre
                cases hTPost : FirTalos.instructions m f
                    (none :: postLabels f rewritten adaptLabels)
                    (postOps f rewritten thenBody) with
                | error _ => simp [hTPost] at hAdOpPost
                | ok thenPost =>
                  rw [hTPost] at hAdOpPost
                  cases hEPost : FirTalos.instructions m f
                      (none :: postLabels f rewritten adaptLabels)
                      (postOps f rewritten elseBody) with
                  | error _ => simp [hEPost] at hAdOpPost
                  | ok elsePost =>
                    rw [hEPost] at hAdOpPost; cases hAdOpPost
                    -- Inspect top of operand stack (identical in `pre` and `post`)
                    cases hPreVals : preLoc.values with
                    | nil =>
                      have hPostVals : postLoc.values = [] := by rw [← hAgree.valuesEq, hPreVals]
                      exact .sameTerminal (.goesWrong (trace store))
                        (fun _ => by simp [targetStepWithTerminal, hPreVals])
                        (fun _ => by simp [targetStepWithTerminal, hPostVals])
                    | cons condVal vs =>
                      have hPostVals : postLoc.values = condVal :: vs := by
                        rw [← hAgree.valuesEq, hPreVals]
                      cases condVal with
                      | i32 cond =>
                        obtain ⟨branchInput, thenFlow, elseFlow, merged, hPop, hTCk, hECk,
                          hMrg, hMergedEquiv, hHeadEq⟩ := checkIfElse_inv hCheckOp
                        have hHeadBranches : headFlow.branches =
                            thenFlow.branches ++ elseFlow.branches := by rw [hHeadEq]
                        have hHeadFallEq : headFlow.fallthrough = merged := by rw [hHeadEq]
                        obtain ⟨hGe1, hBranchLen⟩ := popKinds_length_sim hPop
                        have hVsLen : vs.length = branchInput.length := by
                          have h1 : (Wasm.Value.i32 cond :: vs).length = curStack.length := by
                            rw [← hPreVals]; exact hStackLen
                          simp at h1 hBranchLen ⊢
                          omega
                        have hThenFresh : rewritten = true →
                            containsLabel (freshLoopLabel f) thenBody = false :=
                          fun hR => (containsLabel_ifElse_split (hOpsFresh hR)).1
                        have hElseFresh : rewritten = true →
                            containsLabel (freshLoopLabel f) elseBody = false :=
                          fun hR => (containsLabel_ifElse_split (hOpsFresh hR)).2.1
                        have hPostLabelsNone :
                            postLabels f rewritten (none :: adaptLabels) =
                            none :: postLabels f rewritten adaptLabels := rfl
                        by_cases hZero : cond = 0
                        · -- Enter else branch
                          subst hZero
                          have hArmFall : ∀ s, elseFlow.fallthrough = some s →
                              ∃ s', headFlow.fallthrough = some s' ∧ s'.length = branchInput.length := by
                            intro s hs
                            rw [hs] at hMrg
                            cases htf : thenFlow.fallthrough with
                            | none =>
                              rw [htf] at hMrg
                              simp only [mergeFallthrough, pure, Except.pure, Except.ok.injEq] at hMrg
                              have hEqv := hMergedEquiv s hMrg.symm
                              exact ⟨s, hHeadFallEq.trans hMrg.symm, stackEquivalent_length hEqv⟩
                            | some ts =>
                              rw [htf] at hMrg
                              simp only [mergeFallthrough] at hMrg
                              split at hMrg
                              · simp only [pure, Except.pure, Except.ok.injEq] at hMrg
                                have hEqv := hMergedEquiv ts hMrg.symm
                                exact ⟨ts, hHeadFallEq.trans hMrg.symm, stackEquivalent_length hEqv⟩
                              · simp [throw, throwThe, MonadExceptOf.throw] at hMrg
                          have hArmAnalyzeFall : ∀ a,
                              AssignmentFlow.fallthrough
                                (analyzeInstructions (functionLocalNames f) curAssigned
                                  (AssignmentFlow.needsInitialization
                                    (analyzeInstructions (functionLocalNames f) curAssigned curNeeds thenBody))
                                  elseBody) = some a →
                              ∃ a', AssignmentFlow.fallthrough
                                (analyzeInstruction (functionLocalNames f) curAssigned curNeeds
                                  (.ifElse thenBody elseBody)) = some a' ∧ FVarSubset a' a := by
                            intro a ha
                            simp only [analyzeInstruction, ha]
                            cases AssignmentFlow.fallthrough
                                (analyzeInstructions (functionLocalNames f) curAssigned curNeeds thenBody) with
                            | none => exact ⟨a, rfl, FVarSubset.refl a⟩
                            | some ta =>
                              exact ⟨intersectFVars ta a, rfl, intersectFVars_subset_right ta a⟩
                          have hNewInner := InnerFramesRel.ifElse (branchInput := branchInput)
                            (armAnalyze := analyzeInstructions (functionLocalNames f) curAssigned
                              (AssignmentFlow.needsInitialization
                                (analyzeInstructions (functionLocalNames f) curAssigned curNeeds thenBody))
                              elseBody)
                            hVsLen hRestFresh hAdRestPre hAdRestPost hCheckOp
                            hArmFall
                            (fun b hb => by rw [hHeadBranches]; exact List.mem_append_right _ hb)
                            hArmAnalyzeFall
                            (fun l a hm => by simp only [analyzeInstruction]; exact List.mem_append_right _ hm)
                            (by simp only [analyzeInstruction]; exact FVarSubset.refl _)
                            hCheckRest hFlowSub hAnalyzeSub hInner
                          refine .advance
                            (sPre' := ⟨store, .running { preLoc with values := vs } (elsePre ++ []),
                              (.label 0 vs (restPre ++ curOuterPre) :: innerPre) ++ tailFrames ++ outerPre⟩)
                            (sPost' := ⟨store, .running { postLoc with values := vs } (elsePost ++ []),
                              (.label 0 vs (restPost ++ curOuterPost) :: innerPost) ++
                                postOptLoopFrame res f rewritten postBody ++ outerPost⟩)
                            (SimAdvance.of_single (fun _ => by
                              simp [targetStepWithTerminal, hPreVals]))
                            (SimAdvance.of_single (fun _ => by
                              simp [targetStepWithTerminal, hPostVals]))
                            ?_
                          exact SimState.running (σ := σ) (m := m) (res := res)
                            hFnAt hRewDef hPostBody (hAgree.withValues vs) hVsLen hElseFresh
                            hEPre (by rw [hPostLabelsNone]; exact hEPost)
                            hECk (FlowSub.refl _) (AnalyzeSub.refl _) hNewInner
                            hTail hTailUnrew hOuter
                        · -- Enter then branch
                          have hArmFall : ∀ s, thenFlow.fallthrough = some s →
                              ∃ s', headFlow.fallthrough = some s' ∧ s'.length = branchInput.length := by
                            intro s hs
                            rw [hs] at hMrg
                            cases hef : elseFlow.fallthrough with
                            | none =>
                              rw [hef] at hMrg
                              simp only [mergeFallthrough, pure, Except.pure, Except.ok.injEq] at hMrg
                              have hEqv := hMergedEquiv s hMrg.symm
                              exact ⟨s, hHeadFallEq.trans hMrg.symm, stackEquivalent_length hEqv⟩
                            | some es =>
                              rw [hef] at hMrg
                              simp only [mergeFallthrough] at hMrg
                              split at hMrg
                              · simp only [pure, Except.pure, Except.ok.injEq] at hMrg
                                have hEqv := hMergedEquiv s hMrg.symm
                                exact ⟨s, hHeadFallEq.trans hMrg.symm, stackEquivalent_length hEqv⟩
                              · simp [throw, throwThe, MonadExceptOf.throw] at hMrg
                          have hArmAnalyzeFall : ∀ a,
                              AssignmentFlow.fallthrough
                                (analyzeInstructions (functionLocalNames f) curAssigned curNeeds thenBody) = some a →
                              ∃ a', AssignmentFlow.fallthrough
                                (analyzeInstruction (functionLocalNames f) curAssigned curNeeds
                                  (.ifElse thenBody elseBody)) = some a' ∧ FVarSubset a' a := by
                            intro a ha
                            simp only [analyzeInstruction, ha]
                            cases AssignmentFlow.fallthrough
                                (analyzeInstructions (functionLocalNames f) curAssigned
                                  (AssignmentFlow.needsInitialization
                                    (analyzeInstructions (functionLocalNames f) curAssigned curNeeds thenBody))
                                  elseBody) with
                            | none => exact ⟨a, rfl, FVarSubset.refl a⟩
                            | some ea =>
                              exact ⟨intersectFVars a ea, rfl, intersectFVars_subset_left a ea⟩
                          have hNewInner := InnerFramesRel.ifElse (branchInput := branchInput)
                            (armAnalyze := analyzeInstructions (functionLocalNames f) curAssigned curNeeds thenBody)
                            hVsLen hRestFresh hAdRestPre hAdRestPost hCheckOp
                            hArmFall
                            (fun b hb => by rw [hHeadBranches]; exact List.mem_append_left _ hb)
                            hArmAnalyzeFall
                            (fun l a hm => by simp only [analyzeInstruction]; exact List.mem_append_left _ hm)
                            (by simp only [analyzeInstruction]; exact (analyzeInstructions_mono (functionLocalNames f) curAssigned _ elseBody).1)
                            hCheckRest hFlowSub hAnalyzeSub hInner
                          refine .advance
                            (sPre' := ⟨store, .running { preLoc with values := vs } (thenPre ++ []),
                              (.label 0 vs (restPre ++ curOuterPre) :: innerPre) ++ tailFrames ++ outerPre⟩)
                            (sPost' := ⟨store, .running { postLoc with values := vs } (thenPost ++ []),
                              (.label 0 vs (restPost ++ curOuterPost) :: innerPost) ++
                                postOptLoopFrame res f rewritten postBody ++ outerPost⟩)
                            (SimAdvance.of_single (fun _ => by
                              simp [targetStepWithTerminal, hPreVals, hZero]))
                            (SimAdvance.of_single (fun _ => by
                              simp [targetStepWithTerminal, hPostVals, hZero]))
                            ?_
                          exact SimState.running (σ := σ) (m := m) (res := res)
                            hFnAt hRewDef hPostBody (hAgree.withValues vs) hVsLen hThenFresh
                            hTPre (by rw [hPostLabelsNone]; exact hTPost)
                            hTCk (FlowSub.refl _) (AnalyzeSub.refl _) hNewInner
                            hTail hTailUnrew hOuter
                      | _ =>
                        exact .sameTerminal (.goesWrong (trace store))
                          (fun _ => by simp [targetStepWithTerminal, hPreVals])
                          (fun _ => by simp [targetStepWithTerminal, hPostVals])
          -- ...................................................................
          -- Branch `.br label`
          -- ...................................................................
          | br label =>
            subst hOpCase
            have hOpPostEq :
                (if rewritten then
                  (rewriteInstruction f (freshLoopLabel f)
                    (restartInstructions f (freshLoopLabel f)) (.br label)).1
                 else .br label) = .br label := by
              cases rewritten <;> simp only [rewriteInstruction, ↓reduceIte, Bool.false_eq_true]
            rw [hOpPostEq] at hAdOpPost
            simp only [FirTalos.instruction] at hAdOpPre hAdOpPost
            cases hFind : findLabel? adaptLabels label with
            | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at hAdOpPre
            | some depth =>
              simp only [hFind, pure, Except.pure, Except.ok.injEq] at hAdOpPre
              subst wPre
              have hFindPost : findLabel? (postLabels f rewritten adaptLabels) label = some depth :=
                findLabel?_append_of_some hFind
              simp only [hFindPost, pure, Except.pure, Except.ok.injEq] at hAdOpPost
              subst wPost
              have hBrFlow := check_br_target_valid hCheckOp
              have hBrMem : label ∈ exitFlow.branches :=
                hFlowSub.2 label (List.mem_append_left _ (by simp [hBrFlow]))
              have hBrAnalyze : (label, curAssigned) ∈ AssignmentFlow.branches exitAnalyze := by
                apply hAnalyzeSub.2.1
                rw [analyzeInstructions]
                simp [analyzeInstruction]
              obtain ⟨k, sPre', sPost', hk, hSPre, hSPost, hSim'⟩ :=
                step_break_inner hFnAt hRewDef hPostBody hInner hTail hTailUnrew hOuter
                  hFind hBrMem hBrAnalyze hAgree
              exact .advance
                (SimAdvance.of_silent (SilentSteps.succ (fun _ => rfl) rfl hSPre) (by omega))
                (SimAdvance.of_silent (SilentSteps.succ (fun _ => rfl) rfl hSPost) (by omega))
                hSim'
          -- ...................................................................
          -- Return `.ret`
          -- ...................................................................
          | ret =>
            subst hOpCase
            have hOpPostEq :
                (if rewritten then
                  (rewriteInstruction f (freshLoopLabel f)
                    (restartInstructions f (freshLoopLabel f)) .ret).1
                 else .ret) = .ret := by
              cases rewritten <;> simp only [rewriteInstruction, ↓reduceIte, Bool.false_eq_true]
            rw [hOpPostEq] at hAdOpPost
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hAdOpPre hAdOpPost
            subst wPre wPost
            obtain ⟨hResLen, _⟩ := check_ret_valid hCheckOp
            have hValsResLen : preLoc.values.length = f.results.size := hStackLen.trans hResLen
            have hCtrlAll := hInner.all_control
            -- Pre: beginReturn (1) + unwind innerPre + unwind tailFrames
            have hPreCtrl := unwind_control_return (isAtomic := isAtomic) (trace := trace)
              (terminal := terminal) (classifyTrap := classifyTrap)
              (mod := pre.wasmModule) (env := env) store preLoc.values innerPre
              (tailFrames ++ outerPre) hCtrlAll.1
            obtain ⟨kTail, hPreTail⟩ := unwind_tailFrameChain hRestartAtomic.1 hRestartAtomic.2.1
              hTail store preLoc.values hValsResLen outerPre
            have hPreBeg : ∀ n, stepPre n
                ⟨store, .running preLoc ((.ret :: restPre) ++ curOuterPre),
                  innerPre ++ tailFrames ++ outerPre⟩ =
                .inr ⟨store, .returning preLoc.values, innerPre ++ (tailFrames ++ outerPre)⟩ := by
              intro n; simp [stepPre, targetStepWithTerminal, List.append_assoc]
            have hPreAll : SilentSteps stepPre (1 + innerPre.length + kTail)
                ⟨store, .running preLoc ((.ret :: restPre) ++ curOuterPre),
                  innerPre ++ tailFrames ++ outerPre⟩
                ⟨store, .returning preLoc.values, outerPre⟩ := by
              have h := (SilentSteps.single hPreBeg rfl).trans
                (hPreCtrl.trans hPreTail)
              simpa [Nat.add_assoc] using h
            -- Post: beginReturn (1) + unwind innerPost + (1 if rewritten else 0)
            have hPostCtrl := unwind_control_return (isAtomic := isAtomic) (trace := trace)
              (terminal := terminal) (classifyTrap := classifyTrap)
              (mod := post.wasmModule) (env := env) store preLoc.values innerPost
              (postOptLoopFrame res f rewritten postBody ++ outerPost) hCtrlAll.2.1
            have hPostLoop : ∃ kLoop, SilentSteps stepPost kLoop
                ⟨store, .returning preLoc.values,
                  postOptLoopFrame res f rewritten postBody ++ outerPost⟩
                ⟨store, .returning preLoc.values, outerPost⟩ := by
              cases rewritten with
              | false => exact ⟨0, by simpa [postOptLoopFrame] using SilentSteps.zero _⟩
              | true =>
                exact ⟨1, SilentSteps.single (fun _ => by
                  simp [stepPost, postOptLoopFrame, targetStepWithTerminal]) rfl⟩
            obtain ⟨kLoop, hPostLoopSteps⟩ := hPostLoop
            have hPostAll : SilentSteps stepPost (1 + innerPost.length + kLoop)
                ⟨store, .running postLoc (.ret :: (restPost ++ curOuterPost)),
                  innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩
                ⟨store, .returning preLoc.values, outerPost⟩ := by
              have hBeg : ∀ n, stepPost n
                  ⟨store, .running postLoc (.ret :: (restPost ++ curOuterPost)),
                    innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩ =
                  .inr ⟨store, .returning preLoc.values,
                    innerPost ++ (postOptLoopFrame res f rewritten postBody ++ outerPost)⟩ := by
                intro n
                simp [stepPost, targetStepWithTerminal, hAgree.valuesEq, List.append_assoc]
              have h := (SilentSteps.single hBeg rfl).trans (hPostCtrl.trans hPostLoopSteps)
              simpa [Nat.add_assoc] using h
            exact .advance
              (SimAdvance.of_silent hPreAll (by omega))
              (SimAdvance.of_silent hPostAll (by omega))
              (.returning store preLoc.values (by rwa [hValsResLen]))
          -- ...................................................................
          -- Local get (`.localGet` and `.localGetObject`)
          -- ...................................................................
          | localGet x =>
            subst hOpCase
            have hOpPostEq :
                (if rewritten then
                  (rewriteInstruction f (freshLoopLabel f)
                    (restartInstructions f (freshLoopLabel f)) (.localGet x)).1
                 else .localGet x) = .localGet x := by
              cases rewritten <;> simp only [rewriteInstruction, ↓reduceIte, Bool.false_eq_true]
            rw [hOpPostEq] at hAdOpPost
            simp only [FirTalos.instruction] at hAdOpPre hAdOpPost
            cases hSlot : findFVar? (f.params.toList ++ f.locals.toList) x with
            | none => simp [hSlot, throw, throwThe, MonadExceptOf.throw] at hAdOpPre
            | some slot =>
              simp only [hSlot, pure, Except.pure, Except.ok.injEq] at hAdOpPre hAdOpPost
              subst wPre wPost
              cases hAt : isAtomic (.localGet slot) with
              | false =>
                exact .sameTerminal (.goesWrong (trace store))
                  (fun _ => by simp [targetStepWithTerminal, hAt])
                  (fun _ => by simp [targetStepWithTerminal, hAt])
              | true =>
                have hTracked := localGet_needs_tracked (Or.inl rfl) hAnalyzeSub hInner.needs_subset
                obtain ⟨hGetEq, v, hGetPre⟩ := hAgree.get_eq hSlot hTracked
                have hGetPost : postLoc.get slot = some v := hGetEq.symm.trans hGetPre
                -- Extract `headFlow.fallthrough = some (curStack ++ [kind])`
                simp only [checkInstruction] at hCheckOp
                cases hLK : (CheckContext.localKind?
                    { validationContext m.checkIndex m f with labels := checkLabels } x) with
                | none => simp [hLK, throw, throwThe, MonadExceptOf.throw] at hCheckOp
                | some kind =>
                  simp only [hLK, pure, Except.pure, Except.ok.injEq] at hCheckOp
                  subst headFlow
                  have hRestAnalyzeSub : AnalyzeSub
                      (analyzeInstructions (functionLocalNames f) curAssigned
                        (AssignmentFlow.needsInitialization
                          (analyzeInstruction (functionLocalNames f) curAssigned curNeeds (.localGet x)))
                        rest)
                      exitAnalyze := by
                    have hFall : AssignmentFlow.fallthrough
                        (analyzeInstruction (functionLocalNames f) curAssigned curNeeds (.localGet x)) =
                        some curAssigned := by
                      simp only [analyzeInstruction]; split <;> rfl
                    have hBr : AssignmentFlow.branches
                        (analyzeInstruction (functionLocalNames f) curAssigned curNeeds (.localGet x)) = [] := by
                      simp only [analyzeInstruction]; split <;> rfl
                    have hEq : analyzeInstructions (functionLocalNames f) curAssigned curNeeds (.localGet x :: rest) =
                        analyzeInstructions (functionLocalNames f) curAssigned
                          (AssignmentFlow.needsInitialization
                            (analyzeInstruction (functionLocalNames f) curAssigned curNeeds (.localGet x)))
                          rest := by
                      rw [analyzeInstructions]; dsimp only; rw [hFall, hBr]; simp
                    rwa [← hEq]
                  exact .advance
                    (SimAdvance.of_single (targetStepWithTerminal_localGet hAt hGetPre))
                    (SimAdvance.of_single (targetStepWithTerminal_localGet hAt hGetPost))
                    (.running hFnAt hRewDef hPostBody
                      (by rw [← hAgree.valuesEq]; exact hAgree.withValues (v :: preLoc.values))
                      (by simp [hStackLen]) hRestFresh hAdRestPre hAdRestPost hCheckRest
                      hRestFlowSub hRestAnalyzeSub hInner hTail hTailUnrew hOuter)
          | localGetObject x =>
            subst hOpCase
            have hOpPostEq :
                (if rewritten then
                  (rewriteInstruction f (freshLoopLabel f)
                    (restartInstructions f (freshLoopLabel f)) (.localGetObject x)).1
                 else .localGetObject x) = .localGetObject x := by
              cases rewritten <;> simp only [rewriteInstruction, ↓reduceIte, Bool.false_eq_true]
            rw [hOpPostEq] at hAdOpPost
            simp only [FirTalos.instruction] at hAdOpPre hAdOpPost
            cases hSlot : findFVar? (f.params.toList ++ f.locals.toList) x with
            | none => simp [hSlot, throw, throwThe, MonadExceptOf.throw] at hAdOpPre
            | some slot =>
              simp only [hSlot, pure, Except.pure, Except.ok.injEq] at hAdOpPre hAdOpPost
              subst wPre wPost
              cases hAt : isAtomic (.localGet slot) with
              | false =>
                exact .sameTerminal (.goesWrong (trace store))
                  (fun _ => by simp [targetStepWithTerminal, hAt])
                  (fun _ => by simp [targetStepWithTerminal, hAt])
              | true =>
                have hTracked := localGet_needs_tracked (Or.inr rfl) hAnalyzeSub hInner.needs_subset
                obtain ⟨hGetEq, v, hGetPre⟩ := hAgree.get_eq hSlot hTracked
                have hGetPost : postLoc.get slot = some v := hGetEq.symm.trans hGetPre
                simp only [checkInstruction] at hCheckOp
                cases hLK : (CheckContext.localKind?
                    { validationContext m.checkIndex m f with labels := checkLabels } x) with
                | none => simp [hLK, throw, throwThe, MonadExceptOf.throw] at hCheckOp
                | some kind =>
                  simp only [hLK, Bind.bind, Except.bind] at hCheckOp
                  split at hCheckOp
                  · simp only [pure, Except.pure, Except.ok.injEq] at hCheckOp
                    subst headFlow
                    have hRestAnalyzeSub : AnalyzeSub
                        (analyzeInstructions (functionLocalNames f) curAssigned
                          (AssignmentFlow.needsInitialization
                            (analyzeInstruction (functionLocalNames f) curAssigned curNeeds (.localGetObject x)))
                          rest)
                        exitAnalyze := by
                      have hFall : AssignmentFlow.fallthrough
                          (analyzeInstruction (functionLocalNames f) curAssigned curNeeds (.localGetObject x)) =
                          some curAssigned := by
                        simp only [analyzeInstruction]; split <;> rfl
                      have hBr : AssignmentFlow.branches
                          (analyzeInstruction (functionLocalNames f) curAssigned curNeeds (.localGetObject x)) = [] := by
                        simp only [analyzeInstruction]; split <;> rfl
                      have hEq : analyzeInstructions (functionLocalNames f) curAssigned curNeeds (.localGetObject x :: rest) =
                          analyzeInstructions (functionLocalNames f) curAssigned
                            (AssignmentFlow.needsInitialization
                              (analyzeInstruction (functionLocalNames f) curAssigned curNeeds (.localGetObject x)))
                            rest := by
                        rw [analyzeInstructions]; dsimp only; rw [hFall, hBr]; simp
                      rwa [← hEq]
                    exact .advance
                      (SimAdvance.of_single (targetStepWithTerminal_localGet hAt hGetPre))
                      (SimAdvance.of_single (targetStepWithTerminal_localGet hAt hGetPost))
                      (.running hFnAt hRewDef hPostBody
                        (by rw [← hAgree.valuesEq]; exact hAgree.withValues (v :: preLoc.values))
                        (by simp [hStackLen]) hRestFresh hAdRestPre hAdRestPost hCheckRest
                        hRestFlowSub hRestAnalyzeSub hInner hTail hTailUnrew hOuter)
                  · simp [throw, throwThe, MonadExceptOf.throw] at hCheckOp
          -- ...................................................................
          -- Local set (`.localSet`)
          -- ...................................................................
          | localSet x =>
            subst hOpCase
            have hOpPostEq :
                (if rewritten then
                  (rewriteInstruction f (freshLoopLabel f)
                    (restartInstructions f (freshLoopLabel f)) (.localSet x)).1
                 else .localSet x) = .localSet x := by
              cases rewritten <;> simp only [rewriteInstruction, ↓reduceIte, Bool.false_eq_true]
            rw [hOpPostEq] at hAdOpPost
            simp only [FirTalos.instruction] at hAdOpPre hAdOpPost
            cases hSlot : findFVar? (f.params.toList ++ f.locals.toList) x with
            | none => simp [hSlot, throw, throwThe, MonadExceptOf.throw] at hAdOpPre
            | some slot =>
              simp only [hSlot, pure, Except.pure, Except.ok.injEq] at hAdOpPre hAdOpPost
              subst wPre wPost
              cases hAt : isAtomic (.localSet slot) with
              | false =>
                exact .sameTerminal (.goesWrong (trace store))
                  (fun _ => by simp [targetStepWithTerminal, hAt])
                  (fun _ => by simp [targetStepWithTerminal, hAt])
              | true =>
                obtain ⟨kind, remStack, _, hPop, hHeadEq⟩ := checkLocalSet_inv hCheckOp
                subst hHeadEq
                obtain ⟨hGe1, hRemLen⟩ := popKinds_length_sim hPop
                cases hPreVals : preLoc.values with
                | nil =>
                  rw [hPreVals] at hStackLen; simp at hStackLen hGe1; omega
                | cons v vs =>
                  have hPostVals : postLoc.values = v :: vs := by
                    rw [← hAgree.valuesEq, hPreVals]
                  obtain ⟨preLoc', postLoc', hSetPre, hSetPost, hAgree'⟩ :=
                    hAgree.set_preserves hNodupF v vs hSlot
                  have hVsLen : preLoc'.values.length = remStack.length := by
                    have hPreVals' : preLoc'.values = vs := by
                      unfold Wasm.Locals.set? at hSetPre
                      dsimp only at hSetPre
                      split at hSetPre
                      · cases hSetPre; rfl
                      · split at hSetPre
                        · cases hSetPre; rfl
                        · cases hSetPre
                    rw [hPreVals']
                    have h1 : (v :: vs).length = curStack.length := by
                      rw [← hPreVals]; exact hStackLen
                    simp at h1 hRemLen ⊢; omega
                  have hRestAnalyzeSub : AnalyzeSub
                      (analyzeInstructions (functionLocalNames f)
                        (if isFunctionLocal (functionLocalNames f) x then
                          insertFVar curAssigned x else curAssigned)
                        curNeeds rest)
                      exitAnalyze := by
                    have hEq : analyzeInstructions (functionLocalNames f) curAssigned curNeeds
                        (.localSet x :: rest) =
                        analyzeInstructions (functionLocalNames f)
                          (if isFunctionLocal (functionLocalNames f) x then
                            insertFVar curAssigned x else curAssigned)
                          curNeeds rest := by
                      rw [analyzeInstructions]
                      simp only [analyzeInstruction]
                      cases isFunctionLocal (functionLocalNames f) x <;> simp
                    rwa [← hEq]
                  exact .advance
                    (SimAdvance.of_single (targetStepWithTerminal_localSet hAt hPreVals hSetPre))
                    (SimAdvance.of_single (targetStepWithTerminal_localSet hAt hPostVals hSetPost))
                    (.running hFnAt hRewDef hPostBody hAgree' hVsLen hRestFresh
                      hAdRestPre hAdRestPost hCheckRest hRestFlowSub hRestAnalyzeSub
                      hInner hTail hTailUnrew hOuter)
          -- ...................................................................
          -- Function call (`.call target` — imported OR in-module)
          -- ...................................................................
          | call target =>
            subst hOpCase
            have hOpPostEq :
                (if rewritten then
                  (rewriteInstruction f (freshLoopLabel f)
                    (restartInstructions f (freshLoopLabel f)) (.call target)).1
                 else .call target) = .call target := by
              cases rewritten <;> simp only [rewriteInstruction, ↓reduceIte, Bool.false_eq_true]
            rw [hOpPostEq] at hAdOpPost
            simp only [FirTalos.instruction] at hAdOpPre hAdOpPost
            cases hCIdx : callIndex? m target with
            | none => simp [hCIdx, throw, throwThe, MonadExceptOf.throw] at hAdOpPre
            | some id =>
              simp only [hCIdx, pure, Except.pure, Except.ok.injEq] at hAdOpPre hAdOpPost
              subst wPre wPost
              obtain ⟨sig, remStack, hCSig, hPop, hHeadEq⟩ := checkCall_inv hCheckOp
              subst hHeadEq
              obtain ⟨hParamsGe, hRemLen⟩ := popKinds_length_sim hPop
              have hModSig : m.callSignature? target = some sig := by
                have h1 : m.checkIndex.callSignature? target = some sig := hCSig
                rwa [checkIndex_callSignature?_eq] at h1
              have hRestAnalyzeSub : AnalyzeSub
                  (analyzeInstructions (functionLocalNames f) curAssigned curNeeds rest)
                  exitAnalyze := by
                have hEq : analyzeInstructions (functionLocalNames f) curAssigned curNeeds
                    (.call target :: rest) =
                    analyzeInstructions (functionLocalNames f) curAssigned curNeeds rest := by
                  rw [analyzeInstructions]; simp [analyzeInstruction]
                rwa [← hEq]
              rcases callIndex_signature_of_validateModule align.inputValid hCIdx hModSig with
                ⟨hLtImp, hImpSig⟩ | ⟨gIdx, g, hIdEq, hGAt, hGSig⟩
              · -- Imported host call (`id < m.imports.size`)
                have hImpPre : pre.wasmModule.imports[id]? = some (importDecl (m.imports[id]'hLtImp)) := by
                  rw [hPreImports, List.getElem?_map, Array.getElem?_toList,
                    Array.getElem?_eq_getElem hLtImp, Option.map_some]
                have hImpPost : post.wasmModule.imports[id]? = some (importDecl (m.imports[id]'hLtImp)) := by
                  rw [← align.importsEq]; exact hImpPre
                obtain ⟨hSame, hHeight⟩ := execOne_importedCall_agree_and_height
                  align.importsEq hImpPre hAgree.valuesEq hHostArity
                cases hExecPre : Wasm.execOne 1 pre.wasmModule store preLoc (.call id) env with
                | Fallthrough nextStore nextPre =>
                  rw [hExecPre] at hSame
                  cases hExecPost : Wasm.execOne 1 post.wasmModule store postLoc (.call id) env with
                  | Fallthrough nextStorePost nextPost =>
                    rw [hExecPost] at hSame
                    rcases hSame with ⟨rfl, hPreLocEq, hPostLocEq⟩
                    have hImpParamLen : (importDecl (m.imports[id]'hLtImp)).params.length ≤ preLoc.values.length := by
                      simp [importDecl, hImpSig]; rw [hStackLen]; simpa using hParamsGe
                    have hNextLen := hHeight nextStore nextPre hExecPre hImpParamLen
                    have hStackNext : nextPre.values.length = (remStack ++ sig.results.toList).length := by
                      simp [importDecl, hImpSig] at hNextLen
                      simp [hNextLen, hRemLen, hStackLen, Nat.add_comm]
                    have hNewAgree : LocalAgreement f rewritten curAssigned nextPre nextPost := by
                      rw [hPreLocEq, hPostLocEq]
                      exact hAgree.withValues nextPre.values
                    exact .advance
                      (sPre' := ⟨nextStore, .running nextPre (restPre ++ curOuterPre),
                        innerPre ++ tailFrames ++ outerPre⟩)
                      (sPost' := ⟨nextStore, .running nextPost (restPost ++ curOuterPost),
                        innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩)
                      (SimAdvance.of_single (fun _ => by
                        simp [targetStepWithTerminal, hImpPre, hExecPre]))
                      (SimAdvance.of_single (fun _ => by
                        simp [targetStepWithTerminal, hImpPost, hExecPost]))
                      (.running hFnAt hRewDef hPostBody hNewAgree hStackNext hRestFresh
                        hAdRestPre hAdRestPost hCheckRest hRestFlowSub hRestAnalyzeSub
                        hInner hTail hTailUnrew hOuter)
                  | _ => rw [hExecPost] at hSame; cases hSame
                | Trap trapStore msg =>
                  rw [hExecPre] at hSame
                  cases hExecPost : Wasm.execOne 1 post.wasmModule store postLoc (.call id) env with
                  | Trap trapStorePost msgPost =>
                    rw [hExecPost] at hSame
                    rcases hSame with ⟨rfl, _⟩
                    exact .bothTrap trapStore
                      (fun _ => by simp [targetStepWithTerminal, hImpPre, hExecPre])
                      (fun _ => by simp [targetStepWithTerminal, hImpPost, hExecPost])
                  | _ => rw [hExecPost] at hSame; cases hSame
                | Invalid _ | OutOfFuel | Return _ _ | Break _ _ _ | ReturnCall _ _ _ | Throwing _ _ _ _ =>
                  rw [hExecPre] at hSame
                  cases hExecPost : Wasm.execOne 1 post.wasmModule store postLoc (.call id) env with
                  | Fallthrough _ _ | Trap _ _ => rw [hExecPost] at hSame; cases hSame
                  | Invalid _ | OutOfFuel | Return _ _ | Break _ _ _ | ReturnCall _ _ _ | Throwing _ _ _ _ =>
                    exact .sameTerminal (.goesWrong (trace store))
                      (fun _ => by simp [targetStepWithTerminal, hImpPre, hExecPre])
                      (fun _ => by simp [targetStepWithTerminal, hImpPost, hExecPost])
              · -- In-module function call (`id = m.imports.size + gIdx`)
                subst hIdEq
                have hPreImpLen : pre.wasmModule.imports.length = m.imports.size := by
                  rw [hPreImports]; simp
                have hPostImpLen : post.wasmModule.imports.length = m.imports.size := by
                  rw [← align.importsEq]; exact hPreImpLen
                have hNotImpPre : pre.wasmModule.imports[m.imports.size + gIdx]? = none :=
                  List.getElem?_eq_none (by omega)
                have hNotImpPost : post.wasmModule.imports[m.imports.size + gIdx]? = none :=
                  List.getElem?_eq_none (by omega)
                have hSubPre : m.imports.size + gIdx - pre.wasmModule.imports.length = gIdx := by omega
                have hSubPost : m.imports.size + gIdx - post.wasmModule.imports.length = gIdx := by omega
                obtain ⟨gPre, gPost, hGPreAt, hGPostAt, _, _, _, hGPLen, _, hGRLen,
                  _, _, _, _, _⟩ := align.funcAligned gIdx g hGAt
                have hGPreNumP : gPre.numParams = g.params.size := hGPLen
                have hGPostNumP : gPost.numParams = g.params.size := by
                  change gPost.params.length = g.params.size
                  obtain ⟨gPre', gPost', h1, h2, hPEq, _, _, hPL, _⟩ := align.funcAligned gIdx g hGAt
                  rw [hGPreAt] at h1; cases h1; rw [hGPostAt] at h2; cases h2
                  rw [← hPEq]; exact hPL
                have hGPostResL : gPost.results.length = g.results.size := by
                  obtain ⟨gPre', gPost', h1, h2, _, _, hREq, _, _, hRL, _⟩ := align.funcAligned gIdx g hGAt
                  rw [hGPreAt] at h1; cases h1; rw [hGPostAt] at h2; cases h2
                  rw [← hREq]; exact hRL
                have hGPGe : g.params.size ≤ preLoc.values.length := by
                  rw [hStackLen]; rw [← hGSig] at hParamsGe; simpa [Function.signature] using hParamsGe
                let args := (preLoc.values.take g.params.size).reverse
                have hArgsLen : args.length = g.params.size := by
                  simp [args, Nat.min_eq_left hGPGe]
                have hCallerRemLen : (preLoc.values.drop g.params.size).length = remStack.length := by
                  rw [← hGSig] at hRemLen
                  simp [Function.signature] at hRemLen
                  simp [hRemLen, hStackLen]
                have hResKindsLen : sig.results.toList.length = g.results.size := by
                  rw [← hGSig]; simp [Function.signature]
                have hNewOuter := CallStackRel.cons hFnAt hRewDef hPostBody
                  hResKindsLen hCallerRemLen hAgree hRestFresh hAdRestPre hAdRestPost
                  hCheckRest hRestFlowSub hRestAnalyzeSub hInner hTail hTailUnrew hOuter
                obtain ⟨kEnter, sPost', hEnterPost, hSim'⟩ :=
                  enter_function_sim (isAtomic := isAtomic) (trace := trace)
                    (terminal := terminal) (classifyTrap := classifyTrap) (env := env)
                    align hGAt hGPreAt hGPostAt store args hArgsLen hNewOuter
                have hPreCall : ∀ n, stepPre n
                    ⟨store, .running preLoc ((.call (m.imports.size + gIdx) :: restPre) ++ curOuterPre),
                      innerPre ++ tailFrames ++ outerPre⟩ =
                    .inr ⟨store, .running (gPre.toLocals args) gPre.body,
                      .call g.results.size (preLoc.values.drop g.params.size) preLoc
                        (restPre ++ curOuterPre) :: (innerPre ++ tailFrames ++ outerPre)⟩ := by
                  intro n
                  simp [stepPre, targetStepWithTerminal, hNotImpPre, hSubPre, hGPreAt,
                    hGPreNumP, hGRLen, args]
                have hPostCall : ∀ n, stepPost n
                    ⟨store, .running postLoc ((.call (m.imports.size + gIdx) :: restPost) ++ curOuterPost),
                      innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost⟩ =
                    .inr ⟨store, .running (gPost.toLocals args) gPost.body,
                      .call g.results.size (preLoc.values.drop g.params.size) postLoc
                        (restPost ++ curOuterPost) ::
                        (innerPost ++ postOptLoopFrame res f rewritten postBody ++ outerPost)⟩ := by
                  intro n
                  simp [stepPost, targetStepWithTerminal, hNotImpPost, hSubPost, hGPostAt,
                    hGPostNumP, hGPostResL, hAgree.valuesEq, args]
                exact .advance
                  (SimAdvance.of_single hPreCall)
                  (SimAdvance.of_silent (SilentSteps.succ hPostCall rfl hEnterPost) (by omega))
                  hSim'
          -- ...................................................................
          -- All other non-local, non-call, non-control symbolic instructions
          -- ...................................................................
          | _ =>
            exact step_nonLocalSimple align (by rw [hOpCase]; trivial) hFnAt hRewDef hPostBody
              hAgree hStackLen hRestFresh hAdOpPre hAdOpPost hAdRestPre hAdRestPost
              hCheckOp hCheckRest hRestFlowSub hAnalyzeSub hInner hTail hTailUnrew hOuter

end FirTalos.TailCallRefinement
