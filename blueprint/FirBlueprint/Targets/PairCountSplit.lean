import FirBlueprint.Targets.PairCallIndex
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairScheduleLowered
import FirBlueprint.Targets.PairCaptureTape
import FirBlueprint.Targets.PairCaptureCompile
import FirTalos.ConcreteCompilerCorrectness

/-! Splitting the actual Talos adaptation of `entryRow q.steps` into separate
adapted segments for closure capture (with store to local `2`), prefix and
suffix reference-count schedules (`countCode pre` and `countCode rest`),
closure `dispatch`, and the exact return tail `[.localSet 3, .localGet 3, .ret]`,
derived solely from `ConcreteSupportedFunction`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem functionTerminal_of_last_ret
    (sym : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hLast : fn.body.getLast? = some .ret) :
    functionTerminal sym fn = [] := by
  unfold functionTerminal
  dsimp only
  split
  · split
    · rw [hLast]
    · rfl
  · rfl

private theorem countCode_append_eq (pre rest : List (Bool × Nat)) :
    countCode (pre ++ rest) = countCode pre ++ countCode rest := by
  simp only [countCode, List.flatMap_append]

variable (q : Invocation)

/-- `entryRow q.steps` ends in an explicit `.ret`, so Talos appends no
validation terminal marker to its adapted body. -/
theorem entryRow_functionTerminal_nil (sym : Fir.Wasm.Module) :
    functionTerminal sym (entryRow q.steps) = [] := by
  apply functionTerminal_of_last_ret
  unfold entryRow
  dsimp only
  rw [List.getLast?_append_of_ne_nil _ (by decide)]
  rfl

/-- Any `ConcreteSupportedFunction` for `entryRow q.steps` selects the exact
adapted `entryRow q.steps` function from `target.wasmModule.funcs`, and its
target body is the direct adaptation of `(entryRow q.steps).body`. -/
theorem entryRow_body_adapted
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction q.source ctx (body q.steps) sym (entryRow q.steps)
      target hosts) :
    FirTalos.function sym (entryRow q.steps) = .ok spec.targetFunction ∧
    instructions sym (entryRow q.steps) [] (entryRow q.steps).body =
      .ok spec.targetFunction.body := by
  obtain ⟨_, _, _, projFn, entryFn, hProj, hEntry, hLayout⟩ :=
    q.adapted_internal_functions spec.lowered spec.adapted
  have found := spec.targetFunctionFound
  rw [hLayout] at found
  have hTargetEq : spec.targetFunction = entryFn := by
    cases index : spec.targetFunctionIndex - target.wasmModule.imports.length with
    | zero =>
      rw [index] at found
      rw [q.adapt_projectRow] at hProj
      cases hProj
      have small : spec.targetFunction.body.length = 2 := by
        rw [← Option.some.inj found]
        rfl
      obtain ⟨valueCode, _, value, _, _, compiled, _, adapted, _, _, whole⟩ :=
        CodeAdapted.let_eq spec.bodyAdapted
      cases Except.ok.inj (compiled.symm.trans
        (q.capture_compileLetValue spec.contextProgram spec.localKindsExact))
      rw [spec.targetBodyEq, whole, (q.capture_tape spec adapted).1] at small
      simp only [List.length_append, List.length_cons, List.length_nil] at small
      omega
    | succ k =>
      rw [index] at found
      cases k with
      | zero => exact (Option.some.inj found).symm
      | succ _ => cases found
  rw [hTargetEq]
  refine ⟨hEntry, ?_⟩
  unfold FirTalos.function at hEntry
  cases hBody : instructions sym (entryRow q.steps) [] (entryRow q.steps).body with
  | error _ =>
      rw [hBody] at hEntry
      cases hEntry
  | ok _ =>
      rw [hBody] at hEntry
      simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hEntry
      have hBodyEq := congrArg Wasm.Function.body hEntry
      rw [← hBodyEq, q.entryRow_functionTerminal_nil sym, List.append_nil]

/-- Exact adaptation of the closure-capture prefix including its destination
store to local `2` (`c`). -/
theorem capture_store_adapted
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction q.source ctx (body q.steps) sym (entryRow q.steps)
      target hosts)
    (labels : LabelContext) :
    instructions sym (entryRow q.steps) labels
      [.localGet u, .call (.runtime (partialOp `project)), .localSet c] =
      .ok [.localGet 0, .call 0, .localSet 2] := by
  have hCall : FirTalos.callIndex? sym (.runtime (partialOp `project)) = some 0 :=
    q.callIndex_capture spec
  have hFindU :
      findFVar? ((entryRow q.steps).params.toList ++ (entryRow q.steps).locals.toList) u =
        some 0 := rfl
  have hFindC :
      findFVar? ((entryRow q.steps).params.toList ++ (entryRow q.steps).locals.toList) c =
        some 2 := rfl
  have hU :
      instruction sym (entryRow q.steps) labels (.localGet u) = .ok (.localGet 0) := by
    simp only [instruction, hFindU, pure, Except.pure]
  have hOp :
      instruction sym (entryRow q.steps) labels (.call (.runtime (partialOp `project))) =
        .ok (.call 0) := by
    simp only [instruction, hCall, pure, Except.pure]
  have hC :
      instruction sym (entryRow q.steps) labels (.localSet c) = .ok (.localSet 2) := by
    simp only [instruction, hFindC, pure, Except.pure]
  simp only [instructions, hU, hOp, hC, Bind.bind, Except.bind, pure, Except.pure]

/-- Exact adaptation of the final store-load-return sequence for local `3` (`r`). -/
theorem return_tail_adapted
    (sym : Fir.Wasm.Module) (labels : LabelContext) :
    instructions sym (entryRow q.steps) labels [.localSet r, .localGet r, .ret] =
      .ok [.localSet 3, .localGet 3, .ret] := by
  have hFindR :
      findFVar? ((entryRow q.steps).params.toList ++ (entryRow q.steps).locals.toList) r =
        some 3 := rfl
  have hSet :
      instruction sym (entryRow q.steps) labels (.localSet r) = .ok (.localSet 3) := by
    simp only [instruction, hFindR, pure, Except.pure]
  have hGet :
      instruction sym (entryRow q.steps) labels (.localGet r) = .ok (.localGet 3) := by
    simp only [instruction, hFindR, pure, Except.pure]
  have hRet :
      instruction sym (entryRow q.steps) labels .ret = .ok .ret := by
    simp only [instruction, pure, Except.pure]
  simp only [instructions, hSet, hGet, hRet, Bind.bind, Except.bind, pure, Except.pure]

/-- For any split `pre ++ rest = q.steps`, actual adaptation of `entryRow q.steps`
decomposes into separately adapted segments for closure capture (including store),
`countCode pre`, `countCode rest`, `dispatch`, and `[.localSet r, .localGet r, .ret]`,
with exact capture prefix `[.localGet 0, .call 0, .localSet 2]` and exact return
tail `[.localSet 3, .localGet 3, .ret]`, concatenating to `spec.targetFunction.body`. -/
theorem entryRow_body_count_split
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction q.source ctx (body q.steps) sym (entryRow q.steps)
      target hosts)
    {pre rest : List (Bool × Nat)}
    (hSplit : pre ++ rest = q.steps) :
    ∃ (capCode preCode restCode dispatchCode tailCode : Wasm.Program),
      instructions sym (entryRow q.steps) []
        [.localGet u, .call (.runtime (partialOp `project)), .localSet c] = .ok capCode ∧
      instructions sym (entryRow q.steps) [] (countCode pre) = .ok preCode ∧
      instructions sym (entryRow q.steps) [] (countCode rest) = .ok restCode ∧
      instructions sym (entryRow q.steps) [] dispatch = .ok dispatchCode ∧
      instructions sym (entryRow q.steps) [] [.localSet r, .localGet r, .ret] = .ok tailCode ∧
      capCode = [.localGet 0, .call 0, .localSet 2] ∧
      tailCode = [.localSet 3, .localGet 3, .ret] ∧
      spec.targetFunction.body =
        capCode ++ preCode ++ restCode ++ dispatchCode ++ tailCode := by
  have hWhole := (q.entryRow_body_adapted spec).2
  have hSymBody :
      (entryRow q.steps).body =
        ((([.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
            countCode pre) ++ countCode rest) ++ dispatch) ++
          [.localSet r, .localGet r, .ret] := by
    simp only [entryRow, ← hSplit, countCode_append_eq, List.append_assoc]
  rw [hSymBody] at hWhole
  obtain ⟨prefix4, tailCode, hPrefix4, hTail, hEq4⟩ := instructions_append_eq_ok hWhole
  obtain ⟨prefix3, dispatchCode, hPrefix3, hDispatch, hEq3⟩ := instructions_append_eq_ok hPrefix4
  obtain ⟨prefix2, restCode, hPrefix2, hRest, hEq2⟩ := instructions_append_eq_ok hPrefix3
  obtain ⟨capCode, preCode, hCap, hPre, hEq1⟩ := instructions_append_eq_ok hPrefix2
  have hCapExact : capCode = [.localGet 0, .call 0, .localSet 2] :=
    Except.ok.inj (hCap.symm.trans (q.capture_store_adapted spec []))
  have hTailExact : tailCode = [.localSet 3, .localGet 3, .ret] :=
    Except.ok.inj (hTail.symm.trans (q.return_tail_adapted sym []))
  refine ⟨capCode, preCode, restCode, dispatchCode, tailCode,
    hCap, hPre, hRest, hDispatch, hTail, hCapExact, hTailExact, ?_⟩
  rw [hEq4, hEq3, hEq2, hEq1]

/-- Exact-endpoint form of `entryRow_body_count_split` with the capture prefix
and return tail already substituted. -/
theorem entryRow_body_count_split_exact
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction q.source ctx (body q.steps) sym (entryRow q.steps)
      target hosts)
    {pre rest : List (Bool × Nat)}
    (hSplit : pre ++ rest = q.steps) :
    ∃ (preCode restCode dispatchCode : Wasm.Program),
      instructions sym (entryRow q.steps) [] (countCode pre) = .ok preCode ∧
      instructions sym (entryRow q.steps) [] (countCode rest) = .ok restCode ∧
      instructions sym (entryRow q.steps) [] dispatch = .ok dispatchCode ∧
      spec.targetFunction.body =
        [.localGet 0, .call 0, .localSet 2] ++ preCode ++ restCode ++ dispatchCode ++
          [.localSet 3, .localGet 3, .ret] := by
  obtain ⟨capCode, preCode, restCode, dispatchCode, tailCode,
    _, hPre, hRest, hDispatch, _, hCapExact, hTailExact, hBody⟩ :=
    q.entryRow_body_count_split spec hSplit
  subst hCapExact hTailExact
  exact ⟨preCode, restCode, dispatchCode, hPre, hRest, hDispatch, hBody⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
