import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairOperationOrder

open Fir.Wasm
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem countStep_abiWellFormed (inc : Bool) (n : Nat) :
    (if inc then RuntimeOp.inc n true else RuntimeOp.dec n true none).abiWellFormed = true := by
  cases inc <;> rfl

private theorem countCode_cons (inc : Bool) (n : Nat) (rest : List (Bool × Nat)) :
    countCode ((inc, n) :: rest) =
      .localGet Fir.LeanIR.InterpreterExamples.c ::
        .call (.runtime (if inc then .inc n true else .dec n true none)) ::
        countCode rest := by
  simp [countCode]

private theorem collectInstruction_localGet
    (st : Array RuntimeOp × Std.HashSet RuntimeOp) (v : Lean.FVarId) :
    collectInstruction st (.localGet v) = st := by
  simp [collectInstruction]

private theorem collectRuntimeOp_abiWellFormed
    (st : Array RuntimeOp × Std.HashSet RuntimeOp) (op : RuntimeOp)
    (hInit : st.1.all RuntimeOp.abiWellFormed = true)
    (hOp : op.abiWellFormed = true) :
    (collectInstruction st (.call (.runtime op))).1.all RuntimeOp.abiWellFormed = true := by
  simp only [collectInstruction]
  split
  · exact hInit
  · simp [hInit, hOp]

private theorem collectRuntimeOp_size_le
    (st : Array RuntimeOp × Std.HashSet RuntimeOp) (op : RuntimeOp) :
    (collectInstruction st (.call (.runtime op))).1.size ≤ st.1.size + 1 := by
  simp only [collectInstruction]
  split
  · exact Nat.le_succ _
  · simp

/-- Collecting runtime operations over any `countCode` sequence with the
production collector preserves semantic-ABI well-formedness of the accumulated
operation array. -/
theorem countCode_collectInstruction_abiWellFormed
    (steps : List (Bool × Nat))
    (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hInit : st.1.all RuntimeOp.abiWellFormed = true) :
    ((countCode steps).foldl collectInstruction st).1.all RuntimeOp.abiWellFormed = true := by
  induction steps generalizing st with
  | nil =>
      simpa [countCode] using hInit
  | cons step rest ih =>
      rcases step with ⟨inc, n⟩
      simp only [countCode_cons, List.foldl_cons, collectInstruction_localGet]
      exact ih _ (collectRuntimeOp_abiWellFormed st _ hInit (countStep_abiWellFormed inc n))

/-- Collecting runtime operations over `countCode steps` with the production
collector grows the accumulated operation array by at most one entry per
reference-count step. -/
theorem countCode_collectInstruction_size_le
    (steps : List (Bool × Nat))
    (st : Array RuntimeOp × Std.HashSet RuntimeOp) :
    ((countCode steps).foldl collectInstruction st).1.size ≤ st.1.size + steps.length := by
  induction steps generalizing st with
  | nil =>
      simp [countCode]
  | cons step rest ih =>
      rcases step with ⟨inc, n⟩
      simp only [countCode_cons, List.foldl_cons, List.length_cons, collectInstruction_localGet]
      have hStep := collectRuntimeOp_size_le st
        (if inc then RuntimeOp.inc n true else RuntimeOp.dec n true none)
      have hTail := ih (collectInstruction st
        (.call (.runtime (if inc then RuntimeOp.inc n true else RuntimeOp.dec n true none))))
      omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
