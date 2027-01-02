module

public import FirTalos.HostedCacheGuard
public import FirTalos.HostedDirectCall
public import FirTalos.HostedGeneralSimulationHelpers
import all Fir.Wasm.Validate

/-! # Recovering the guard and its continuation from a compiled nullary call -/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler
open Fir.Wasm Fir.Wasm.Concrete.SpecHeap

private theorem bind_success {α β ε : Type} {v : Except ε α}
    {k : α → Except ε β} {b : β} (ok : (v >>= k) = .ok b) :
    ∃ a, v = .ok a ∧ k a = .ok b := by
  cases v with
  | error => contradiction
  | ok a => exact ⟨a, rfl, ok⟩

private theorem cachedGlobalGet_push {ctx : CheckContext} {s : OperandStack}
    {index : Nat} {kind : AbiKind} {flow : Flow}
    (checked : checkInstruction ctx (some s) (.globalGet index kind) = .ok flow) :
    flow.fallthrough = some (s ++ [kind]) := by
  unfold checkInstruction at checked
  cases global : ctx.globalKinds[index]? with
  | none => simp [global] at checked
  | some expected =>
      cases compatible : (kind == expected) with
      | false => simp [global, compatible] at checked
      | true =>
          simp only [global, compatible, ↓reduceIte, pure, Except.pure,
            Except.ok.injEq] at checked
          cases checked
          rfl

private theorem cachedIfElse_emptyThen_push {ctx : CheckContext}
    {s : OperandStack} {body : List Instruction} {flow : Flow}
    (checked : checkInstruction ctx (some (s ++ [.uint32])) (.ifElse [] body) = .ok flow) :
    flow.fallthrough = some s := by
  have popped : popKinds ctx.function.name (s ++ [.uint32]) [.uint32] = .ok s := by
    unfold popKinds
    simp [stackMatches, AbiKind.leanCompatible, AbiKind.refines, pure, Except.pure]
  unfold checkInstruction at checked
  have branchInput :
      (some (s ++ [.uint32])).mapM (fun stack => do
        popKinds ctx.function.name stack [.uint32]) = .ok (some s) := by
    simp [popped]
  rw [branchInput] at checked
  simp only [Bind.bind, Except.bind, pure, Except.pure, checkInstructions] at checked
  have zipSelf : ∀ stack : OperandStack,
      List.zip stack stack = stack.map fun kind => (kind, kind) := by
    intro stack
    induction stack with
    | nil => rfl
    | cons head tail ih => simp [ih]
  have selfMatch : ∀ stack : OperandStack, stackMatches stack stack = true := by
    intro stack
    simp [stackMatches, zipSelf stack, AbiKind.leanCompatible, AbiKind.refines]
  have selfEquivalent : stackEquivalent s s = true := by
    simp [stackEquivalent, selfMatch]
  cases bodyCheck : checkInstructions ctx (some s) body with
  | error err => simp [bodyCheck] at checked
  | ok bodyFlow =>
      cases bodyFall : bodyFlow.fallthrough with
      | none =>
          simp [bodyCheck, bodyFall, mergeFallthrough] at checked
          simp only [pure, Except.pure] at checked
          rw [selfEquivalent] at checked
          simp at checked
          cases checked
          rfl
      | some actual =>
          cases equivalent : stackEquivalent s actual with
          | false =>
              simp [bodyCheck, bodyFall, mergeFallthrough, equivalent,
                Functor.map, Except.map] at checked
          | true =>
              simp [bodyCheck, bodyFall, mergeFallthrough, equivalent] at checked
              simp only [pure, Except.pure] at checked
              rw [selfEquivalent] at checked
              simp at checked
              cases checked
              rfl

/-- The cache guard preserves its input stack and pushes exactly the cached
result kind, for every caller stack and every successful symbolic check. -/
theorem compiledCacheGuard_push {ctx : CheckContext} {name : Name}
    {slot : Nat} {kind : AbiKind} {s : OperandStack} {flow : Flow}
    (checked : checkInstructions ctx (some s) (cacheGuard name name slot kind) = .ok flow) :
    flow.fallthrough = some (s ++ [kind]) := by
  simp only [cacheGuard] at checked
  obtain ⟨getFlow, afterGet, hGet, hAfterGet, rfl⟩ := checkInstructions_cons_ok checked
  have getFall := cachedGlobalGet_push hGet
  rw [getFall] at hAfterGet
  obtain ⟨ifFlow, afterIf, hIf, hAfterIf, rfl⟩ := checkInstructions_cons_ok hAfterGet
  have ifFall := cachedIfElse_emptyThen_push hIf
  rw [ifFall] at hAfterIf
  obtain ⟨lastFlow, emptyFlow, hLast, hEmpty, rfl⟩ := checkInstructions_cons_ok hAfterIf
  have lastFall := cachedGlobalGet_push hLast
  simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at hEmpty
  subst emptyFlow
  simpa using lastFall

/-- Successful compilation of a nullary named call supplies the declaration,
result kind, and cache slot required by the adapter inversion. -/
theorem cachedCall_compile_facts
    {ctx : Fir.Wasm.Context} {mod : Spec.Module} {d : LCNF.LetDecl .impure}
    {tail : Spec.Code} {name : Name} {code : List Fir.Wasm.Instruction}
    (programEq : ctx.program = mod.program)
    (value : d.value = .fap name #[])
    (compiled : compileCode ctx (.let d tail) = .ok code) :
    ∃ decl kind slot,
      mod.program.findDecl? name = some decl ∧
      decl.params.isEmpty = true ∧
      effectiveDeclarationResultKind? decl = some kind ∧
      ctx.cachedDeclarations.findIdx? (· == name) = some slot := by
  obtain ⟨valueCode, restCode, valueCompiled, restCompiled, _⟩ :=
    compileCode_let_inv compiled
  unfold compileLetValue at valueCompiled
  rw [value] at valueCompiled
  obtain ⟨_, _, valueCompiled⟩ := bind_success valueCompiled
  cases hFind : ctx.program.findDecl? name with
  | none =>
      simp [hFind, throw, throwThe, MonadExceptOf.throw] at valueCompiled
  | some decl =>
      by_cases noParams : decl.params.isEmpty = true
      · cases hResult : effectiveDeclarationResultKind? decl with
        | none =>
            simp [hFind, noParams, hResult, throw, throwThe,
              MonadExceptOf.throw] at valueCompiled
        | some kind =>
            cases hIndex : ctx.cachedDeclarations.findIdx? (· == name) with
            | none =>
                simp [hFind, noParams, hResult, hIndex, throw, throwThe,
                  MonadExceptOf.throw] at valueCompiled
            | some slot =>
                refine ⟨decl, kind, slot, ?_, noParams, hResult, rfl⟩
                rw [← programEq]
                exact hFind
      · have paramsNonempty : decl.params.isEmpty = false := by
          cases h : decl.params.isEmpty <;> simp_all
        have sizeNeZero : decl.params.size ≠ 0 := by
          intro sizeEq
          simp [Array.isEmpty, sizeEq] at paramsNonempty
        have zeroNeSize : 0 ≠ decl.params.size := Ne.symm sizeNeZero
        simp [hFind, paramsNonempty, Fir.Wasm.compileDeclarationArguments,
          zeroNeSize, throw, throwThe, MonadExceptOf.throw] at valueCompiled
        cases valueCompiled

/-- The compiler facts feed the real adapter inversion, exposing the numeric
evaluator/cacheSet calls, local destination, and emitted continuation. -/
theorem cachedCall_emitted
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {ctx : Fir.Wasm.Context} {mod : Spec.Module} {d : LCNF.LetDecl .impure}
    {tail : Spec.Code} {name : Name} {code : List Fir.Wasm.Instruction}
    {program : Wasm.Program}
    (programEq : ctx.program = mod.program)
    (value : d.value = .fap name #[])
    (compiled : compileCode ctx (.let d tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program) :
    ∃ decl kind slot evalId setId dest rest last,
      mod.program.findDecl? name = some decl ∧
      decl.params.isEmpty = true ∧
      effectiveDeclarationResultKind? decl = some kind ∧
      ctx.cachedDeclarations.findIdx? (· == name) = some slot ∧
      callIndex? source (.declaration name) = some evalId ∧
      callIndex? source (.runtime (.cacheSet name kind)) = some setId ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some dest ∧
      compileCode ctx tail = .ok rest ∧
      instructions source fn labels rest = .ok last ∧
      program = cacheGuardProgram slot evalId setId ++ [.localSet dest] ++ last := by
  obtain ⟨decl, kind, slot, found, nullary, result, index⟩ :=
    cachedCall_compile_facts programEq value compiled
  have foundCtx : ctx.program.findDecl? name = some decl := by
    rw [programEq]
    exact found
  obtain ⟨evalId, setId, dest, rest, last, evalCall, setCall, localLookup, restCompiled,
      restEmitted, shape⟩ :=
    cachedLet_adapted value foundCtx nullary result index compiled emitted
  exact ⟨decl, kind, slot, evalId, setId, dest, rest, last, found, nullary,
    result, index, evalCall, setCall, localLookup, restCompiled, restEmitted, by
      simpa [List.append_assoc] using shape⟩

/-- Combine the concrete cache guard spine with whole-body validation,
arbitrary active labels, and the local-kind premise for `KindSound.bind`. -/
theorem cachedCall_validated_continuation
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {checkLabels : List Fir.Wasm.LabelTarget}
    {ctx : Fir.Wasm.Context} {mod : Spec.Module} {d : LCNF.LetDecl .impure}
    {tail : Spec.Code} {name : Name} {code : List Fir.Wasm.Instruction}
    {program : Wasm.Program} {flow : Flow}
    (programEq : ctx.program = mod.program)
    (value : d.value = .fap name #[])
    (compiled : compileCode ctx (.let d tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program)
    (nodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (validated : checkInstructions (fnCheckContextWithLabels source fn checkLabels)
      (some []) code = .ok flow) :
    ∃ decl kind slot evalId setId dest rest last restFlow,
      mod.program.findDecl? name = some decl ∧
      decl.params.isEmpty = true ∧
      effectiveDeclarationResultKind? decl = some kind ∧
      ctx.cachedDeclarations.findIdx? (· == name) = some slot ∧
      callIndex? source (.declaration name) = some evalId ∧
      callIndex? source (.runtime (.cacheSet name kind)) = some setId ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some dest ∧
      (∃ destKind,
        findLocalKind? (fn.params.toList ++ fn.locals.toList) d.fvarId = some destKind ∧
        kind.leanCompatible destKind = true) ∧
      compileCode ctx tail = .ok rest ∧
      instructions source fn labels rest = .ok last ∧
      program = cacheGuardProgram slot evalId setId ++ [.localSet dest] ++ last ∧
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) rest = .ok restFlow ∧
      ∀ label, label ∈ restFlow.branches → label ∈ flow.branches := by
  obtain ⟨decl, kind, slot, evalId, setId, dest, rest, last,
      found, nullary, result, index, evalCall, setCall, localLookup, restCompiled,
      restEmitted, physicalShape⟩ := cachedCall_emitted programEq value compiled emitted
  have foundCtx : ctx.program.findDecl? name = some decl := by
    rw [programEq]
    exact found
  obtain ⟨valueCode, restCode, valueCompiled, restCodeCompiled, codeShape⟩ :=
    compileCode_let_inv compiled
  have guardShape : valueCode = cacheGuard name name slot kind := by
    unfold compileLetValue at valueCompiled
    rw [value] at valueCompiled
    cases letKind : letValueKind d with
    | error => simp [letKind, bind, Except.bind] at valueCompiled
    | ok _ =>
        simp [letKind, foundCtx, nullary, result, index, bind, Except.bind,
          pure, Except.pure] at valueCompiled
        exact valueCompiled.symm
  have restEq : restCode = rest := by
    rw [restCompiled] at restCodeCompiled
    injection restCodeCompiled with equal
    exact equal.symm
  have codeEq : code = cacheGuard name name slot kind ++ [.localSet d.fvarId] ++ rest := by
    simpa [guardShape, restEq, List.append_assoc] using codeShape
  have whole : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
      (cacheGuard name name slot kind ++ [.localSet d.fvarId] ++ rest) = .ok flow := by
    rw [← codeEq]
    exact validated
  have guardPush : ∀ (s : OperandStack) (f : Flow),
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some s)
        (cacheGuard name name slot kind) = .ok f →
      ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = kind := by
    intro s f checkedGuard
    exact ⟨kind, compiledCacheGuard_push checkedGuard, rfl⟩
  obtain ⟨resultKind, destKind, restFlow, resultEq, findDestKind,
      compatible, tailValid, branches⟩ :=
    checkInstructions_let_rest_kind_labels nodup guardPush whole
  subst resultKind
  exact ⟨decl, kind, slot, evalId, setId, dest, rest, last, restFlow,
    found, nullary, result, index, evalCall, setCall, localLookup,
    ⟨destKind, findDestKind, compatible⟩, restCompiled, restEmitted,
    physicalShape, tailValid, branches⟩

end FirTalos.HostedSteps
