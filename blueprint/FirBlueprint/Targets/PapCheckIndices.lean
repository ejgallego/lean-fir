import FirBlueprint.Targets.PapTargetPair
import FirTalos.Adapter
import FirTalos.ConcreteRuntimeAlignment

/-! Direct import-slot and instruction-adaptation resolution for every runtime
operation in `(pairModule q).runtimeOperations`, derived solely from the
`mapIdx runtimeImport` layout of `(pairModule q).imports` without validation or
adapted-target premises. -/

open Lean Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem pairModule_imports_eq (q : Invocation) :
    (pairModule q).imports = (pairModule q).runtimeOperations.mapIdx runtimeImport :=
  rfl

private theorem pairModule_runtimeOp_callIndex_isSome (q : Invocation)
    {op : RuntimeOp} (hMem : op ∈ (pairModule q).runtimeOperations) :
    ∃ id, FirTalos.callIndex? (pairModule q) (.runtime op) = some id := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hMem
  cases hFind : FirTalos.callIndex? (pairModule q) (.runtime (pairModule q).runtimeOperations[i]) with
  | some id =>
      exact ⟨id, rfl⟩
  | none =>
      exfalso
      have hNone :
          (pairModule q).imports.findIdx?
            (fun sourceImport =>
              sourceImport.operation? == some (pairModule q).runtimeOperations[i]) = none := by
        simpa [FirTalos.callIndex?, FirTalos.findImportTarget?] using hFind
      have hiImp : i < (pairModule q).imports.size := by
        simpa [pairModule_imports_eq] using hi
      have hFalse :
          ((pairModule q).imports[i].operation? ==
            some (pairModule q).runtimeOperations[i]) = false := by
        have hAll := Array.findIdx?_eq_none_iff.mp hNone
        exact Bool.eq_false_iff.mpr (by
          intro hTrue
          exact absurd hTrue
            (by simpa using hAll (pairModule q).imports[i] (Array.getElem_mem hiImp)))
      have hAt :
          (pairModule q).imports[i] =
            runtimeImport i (pairModule q).runtimeOperations[i] := by
        simp [pairModule_imports_eq]
      rw [hAt] at hFalse
      simp [runtimeImport, Import.operation?] at hFalse

/-- Any runtime operation recorded in `(pairModule q).runtimeOperations` has an
in-bounds import index selected by `FirTalos.callIndex?`, matching both
`(pairModule q).runtimeOperations[id]? = some op` and an import entry at
`(pairModule q).imports[id]?` with the exact runtime key and signature. -/
theorem pairModule_runtimeOp_callIndex (q : Invocation)
    {op : RuntimeOp} (hMem : op ∈ (pairModule q).runtimeOperations) :
    ∃ id imp,
      id < (pairModule q).imports.size ∧
      FirTalos.callIndex? (pairModule q) (.runtime op) = some id ∧
      (pairModule q).runtimeOperations[id]? = some op ∧
      (pairModule q).imports[id]? = some imp ∧
      imp.key = .runtime op ∧
      imp.signature = op.signature := by
  obtain ⟨id, hCall⟩ := pairModule_runtimeOp_callIndex_isSome q hMem
  have hFind :
      (pairModule q).imports.findIdx?
        (fun sourceImport => sourceImport.operation? == some op) = some id := by
    simpa [FirTalos.callIndex?, FirTalos.findImportTarget?] using hCall
  obtain ⟨hLt, hMatch, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFind
  have hLtOps : id < (pairModule q).runtimeOperations.size := by
    simpa [pairModule_imports_eq] using hLt
  have hImpEq :
      (pairModule q).imports[id] =
        runtimeImport id (pairModule q).runtimeOperations[id] := by
    simp [pairModule_imports_eq]
  have hOpEq : (pairModule q).runtimeOperations[id] = op := by
    have hEq : (pairModule q).imports[id].operation? = some op := beq_iff_eq.mp hMatch
    rw [hImpEq] at hEq
    simpa [runtimeImport, Import.operation?] using hEq
  refine ⟨id, (pairModule q).imports[id], hLt, hCall, ?_, Array.getElem?_eq_getElem hLt, ?_, ?_⟩
  · rw [Array.getElem?_eq_getElem hLtOps, hOpEq]
  · rw [hImpEq, hOpEq]
    rfl
  · rw [hImpEq, hOpEq]
    rfl

/-- A resolved runtime `callIndex?` in `pairModule q` adapts
`.call (.runtime op)` to `.ok (.call id)` for any symbolic function and label
context. -/
theorem pairModule_instruction_call_runtime_of_callIndex (q : Invocation)
    {op : RuntimeOp} {id : Nat}
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime op) = some id)
    (fn : Fir.Wasm.Function) (labels : FirTalos.LabelContext) :
    FirTalos.instruction (pairModule q) fn labels (.call (.runtime op)) = .ok (.call id) := by
  simp [FirTalos.instruction, hCall, pure, Except.pure]

/-- Every runtime operation in `(pairModule q).runtimeOperations` resolves to an
in-bounds import slot with matching runtime operation, key, and signature, and
adapts `.call (.runtime op)` to `.ok (.call id)` in any function and label
context. -/
theorem pairModule_runtimeOp_call_adapt (q : Invocation)
    {op : RuntimeOp} (hMem : op ∈ (pairModule q).runtimeOperations) :
    ∃ id imp,
      id < (pairModule q).imports.size ∧
      FirTalos.callIndex? (pairModule q) (.runtime op) = some id ∧
      (pairModule q).runtimeOperations[id]? = some op ∧
      (pairModule q).imports[id]? = some imp ∧
      imp.key = .runtime op ∧
      imp.signature = op.signature ∧
      ∀ (fn : Fir.Wasm.Function) (labels : FirTalos.LabelContext),
        FirTalos.instruction (pairModule q) fn labels (.call (.runtime op)) = .ok (.call id) := by
  obtain ⟨id, imp, hLt, hCall, hOpAt, hImpAt, hKey, hSig⟩ := pairModule_runtimeOp_callIndex q hMem
  exact ⟨id, imp, hLt, hCall, hOpAt, hImpAt, hKey, hSig,
    fun fn labels => pairModule_instruction_call_runtime_of_callIndex q hCall fn labels⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
