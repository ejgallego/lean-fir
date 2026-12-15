import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairModuleFamily
import FirTalos.Adapter
import FirTalos.ConcreteRuntimeAlignment

/-! Direct import-slot and instruction-adaptation resolution for every runtime
operation in `q.symbolicModule.runtimeOperations`, derived solely from the
`mapIdx runtimeImport` layout of `q.symbolicModule.imports` without validation
or adapted-target premises. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem symbolicModule_imports_eq :
    q.symbolicModule.imports = q.symbolicModule.runtimeOperations.mapIdx runtimeImport :=
  rfl

private theorem runtimeOp_callIndex_isSome
    {op : RuntimeOp} (hMem : op ∈ q.symbolicModule.runtimeOperations) :
    ∃ id, FirTalos.callIndex? q.symbolicModule (.runtime op) = some id := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hMem
  cases hFind : FirTalos.callIndex? q.symbolicModule (.runtime q.symbolicModule.runtimeOperations[i]) with
  | some id =>
      exact ⟨id, rfl⟩
  | none =>
      exfalso
      have hNone :
          q.symbolicModule.imports.findIdx?
            (fun sourceImport =>
              sourceImport.operation? == some q.symbolicModule.runtimeOperations[i]) = none := by
        simpa [FirTalos.callIndex?, FirTalos.findImportTarget?] using hFind
      have hiImp : i < q.symbolicModule.imports.size := by
        simpa [symbolicModule_imports_eq] using hi
      have hFalse :
          (q.symbolicModule.imports[i].operation? ==
            some q.symbolicModule.runtimeOperations[i]) = false := by
        have hAll := Array.findIdx?_eq_none_iff.mp hNone
        exact Bool.eq_false_iff.mpr (by
          intro hTrue
          exact absurd hTrue (by simpa using hAll q.symbolicModule.imports[i] (Array.getElem_mem hiImp)))
      have hAt :
          q.symbolicModule.imports[i] =
            runtimeImport i q.symbolicModule.runtimeOperations[i] := by
        simp [symbolicModule_imports_eq]
      rw [hAt] at hFalse
      simp [runtimeImport, Import.operation?] at hFalse

/-- Any runtime operation recorded in `q.symbolicModule.runtimeOperations` has an
in-bounds import index selected by `FirTalos.callIndex?`, whose import entry at
`q.symbolicModule.imports[id]?` carries the exact runtime key and signature. -/
theorem runtimeOp_callIndex
    {op : RuntimeOp} (hMem : op ∈ q.symbolicModule.runtimeOperations) :
    ∃ id imp,
      id < q.symbolicModule.imports.size ∧
      FirTalos.callIndex? q.symbolicModule (.runtime op) = some id ∧
      q.symbolicModule.imports[id]? = some imp ∧
      imp.key = .runtime op ∧
      imp.signature = op.signature := by
  obtain ⟨id, hCall⟩ := q.runtimeOp_callIndex_isSome hMem
  have hFind :
      q.symbolicModule.imports.findIdx?
        (fun sourceImport => sourceImport.operation? == some op) = some id := by
    simpa [FirTalos.callIndex?, FirTalos.findImportTarget?] using hCall
  obtain ⟨hLt, hMatch, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFind
  have hLtOps : id < q.symbolicModule.runtimeOperations.size := by
    simpa [symbolicModule_imports_eq] using hLt
  have hImpEq :
      q.symbolicModule.imports[id] =
        runtimeImport id q.symbolicModule.runtimeOperations[id] := by
    simp [symbolicModule_imports_eq]
  have hOpEq : q.symbolicModule.runtimeOperations[id] = op := by
    have hEq : q.symbolicModule.imports[id].operation? = some op := beq_iff_eq.mp hMatch
    rw [hImpEq] at hEq
    simpa [runtimeImport, Import.operation?] using hEq
  refine ⟨id, q.symbolicModule.imports[id], hLt, hCall, Array.getElem?_eq_getElem hLt, ?_, ?_⟩
  · rw [hImpEq, hOpEq]
    rfl
  · rw [hImpEq, hOpEq]
    rfl

/-- A resolved runtime `callIndex?` adapts `.call (.runtime op)` to `.call id`
for any symbolic function and label context. -/
theorem instruction_call_runtime_of_callIndex
    {op : RuntimeOp} {id : Nat}
    (hCall : FirTalos.callIndex? q.symbolicModule (.runtime op) = some id)
    (fn : Fir.Wasm.Function) (labels : FirTalos.LabelContext) :
    FirTalos.instruction q.symbolicModule fn labels (.call (.runtime op)) = .ok (.call id) := by
  simp [FirTalos.instruction, hCall, pure, Except.pure]

/-- Every runtime operation in `q.symbolicModule.runtimeOperations` resolves to
an in-bounds import slot with exact key and signature, and adapts `.call
(.runtime op)` to `.ok (.call id)` in any function and label context. -/
theorem runtimeOp_call_adapt
    {op : RuntimeOp} (hMem : op ∈ q.symbolicModule.runtimeOperations) :
    ∃ id imp,
      id < q.symbolicModule.imports.size ∧
      FirTalos.callIndex? q.symbolicModule (.runtime op) = some id ∧
      q.symbolicModule.imports[id]? = some imp ∧
      imp.key = .runtime op ∧
      imp.signature = op.signature ∧
      ∀ (fn : Fir.Wasm.Function) (labels : FirTalos.LabelContext),
        FirTalos.instruction q.symbolicModule fn labels (.call (.runtime op)) = .ok (.call id) := by
  obtain ⟨id, imp, hLt, hCall, hAt, hKey, hSig⟩ := q.runtimeOp_callIndex hMem
  exact ⟨id, imp, hLt, hCall, hAt, hKey, hSig,
    fun fn labels => q.instruction_call_runtime_of_callIndex hCall fn labels⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
