import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairModuleValidation
import FirBlueprint.Targets.PairRuntimeMembers
import Fir.Wasm.Validate
import Batteries.Tactic.OpenPrivate
import Std.Data.HashSet.Lemmas

/-! Runtime-operation `CheckIndex.callSignature?` lookup lemmas for arbitrary
pair-program invocations `q : Invocation`. -/

open Lean Fir.Wasm
open private FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.collected
  from FirBlueprint.Targets.PairModuleValidation

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Exact runtime-call lookup equation for the `CheckIndex` of `q.symbolicModule`. -/
theorem checkIndex_callSignature?_runtime (q : Invocation) (op : RuntimeOp) :
    q.symbolicModule.checkIndex.callSignature? (.runtime op) =
      if q.symbolicModule.runtimeOperations.contains op then some op.signature else none := by
  have hKeys :
      q.symbolicModule.imports.toList.map Fir.Wasm.Import.operation? =
        q.symbolicModule.runtimeOperations.toList.map some := by
    apply List.ext_getElem
    · simp [symbolicModule]
    · intro i hi hj
      simp [symbolicModule, runtimeImport, Fir.Wasm.Import.operation?]
  have hIndexed :
      q.symbolicModule.checkIndex.runtimeCalls.contains op =
        q.symbolicModule.runtimeOperations.contains op := by
    simp only [Module.checkIndex, ← Array.foldl_toList]
    have hFold :=
      FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.collected
        _ _ hKeys (Std.HashSet.emptyWithCapacity q.symbolicModule.runtimeOperations.size) op
    exact hFold.trans (by simp)
  simp only [CheckIndex.callSignature?, hIndexed]

/-- Positive runtime-call lookup for any operation collected in `q.symbolicModule`. -/
theorem checkIndex_callSignature?_runtime_of_mem (q : Invocation) {op : RuntimeOp}
    (hMem : op ∈ q.symbolicModule.runtimeOperations) :
    q.symbolicModule.checkIndex.callSignature? (.runtime op) = some op.signature := by
  rw [checkIndex_callSignature?_runtime]
  simp [hMem]

/-- Positive runtime-call lookup for any scheduled count step in `q.steps`. -/
theorem checkIndex_callSignature?_step (q : Invocation) {flag : Bool} {n : Nat}
    (hStep : (flag, n) ∈ q.steps) :
    q.symbolicModule.checkIndex.callSignature?
        (.runtime (if flag then RuntimeOp.inc n true else RuntimeOp.dec n true none)) =
      some (if flag then RuntimeOp.inc n true else RuntimeOp.dec n true none).signature := by
  apply checkIndex_callSignature?_runtime_of_mem
  exact (mem_collectRuntimeOps_iff q _).mpr (Or.inr ⟨flag, n, hStep, rfl⟩)

/-- Positive runtime-call lookup for a scheduled increment step `(true, n) ∈ q.steps`. -/
theorem checkIndex_callSignature?_inc (q : Invocation) {n : Nat}
    (hStep : (true, n) ∈ q.steps) :
    q.symbolicModule.checkIndex.callSignature? (.runtime (.inc n true)) =
      some (RuntimeOp.inc n true).signature := by
  simpa using q.checkIndex_callSignature?_step hStep

/-- Positive runtime-call lookup for a scheduled decrement step `(false, n) ∈ q.steps`. -/
theorem checkIndex_callSignature?_dec (q : Invocation) {n : Nat}
    (hStep : (false, n) ∈ q.steps) :
    q.symbolicModule.checkIndex.callSignature? (.runtime (.dec n true none)) =
      some (RuntimeOp.dec n true none).signature := by
  simpa using q.checkIndex_callSignature?_step hStep

/-- Positive runtime-call lookup for any fixed (non-count) operation of the pair program. -/
theorem checkIndex_callSignature?_fixed (q : Invocation) {op : RuntimeOp}
    (hOp : op ∈ operations) (hInc : op ≠ .inc 1 true) (hDec : op ≠ .dec 1 true none) :
    q.symbolicModule.checkIndex.callSignature? (.runtime op) = some op.signature := by
  apply checkIndex_callSignature?_runtime_of_mem
  exact (mem_collectRuntimeOps_iff q op).mpr (Or.inl ⟨hOp, hInc, hDec⟩)

/-- Positive runtime-call lookup for the fixed `partialOp` closure operations. -/
theorem checkIndex_callSignature?_partialOp (q : Invocation) {name : Name}
    (hName : name = `project ∨ name = `main) :
    q.symbolicModule.checkIndex.callSignature? (.runtime (partialOp name)) =
      some (partialOp name).signature := by
  rcases hName with rfl | rfl <;>
    exact q.checkIndex_callSignature?_fixed (by simp [operations])
      (by simp [partialOp]) (by simp [partialOp])

/-- Positive runtime-call lookup for the fixed `fieldOp` closure operations. -/
theorem checkIndex_callSignature?_fieldOp (q : Invocation) {name : Name}
    (hName : name = `project ∨ name = `main) :
    q.symbolicModule.checkIndex.callSignature? (.runtime (fieldOp name)) =
      some (fieldOp name).signature := by
  rcases hName with rfl | rfl <;>
    exact q.checkIndex_callSignature?_fixed (by simp [operations])
      (by simp [fieldOp]) (by simp [fieldOp])

/-- Positive runtime-call lookup for the fixed `closureMatches` operations. -/
theorem checkIndex_callSignature?_closureMatches (q : Invocation) {name : Name} {fixed : Nat}
    (hName : name = `project ∨ name = `main) (hFixed : fixed = 0 ∨ fixed = 1) :
    q.symbolicModule.checkIndex.callSignature? (.runtime (.closureMatches name 2 fixed)) =
      some (RuntimeOp.closureMatches name 2 fixed).signature := by
  rcases hName with rfl | rfl <;> rcases hFixed with rfl | rfl <;>
    exact q.checkIndex_callSignature?_fixed (by simp [operations]) (by simp) (by simp)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
