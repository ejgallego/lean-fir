import FirBlueprint.Targets.PairProgram
import FirTalos.ConcreteRuntimeAlignment
import Std.Data.HashSet.Lemmas

open Fir.Wasm
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

/-- First-use runtime operation order for the two-function pair program. -/
theorem pair_collected (first : Bool) :
    collectRuntimeOps #[projectRow first, entryRow schedule] = operations := by
  have hpm : (`project : Lean.Name) ≠ `main := by decide
  simp only [projectRow, entryRow, schedule, countCode, dispatch, branches,
    partialOp, fieldOp,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, collectInstruction,
    Std.HashSet.contains_insert, Std.HashSet.contains_emptyWithCapacity,
    Bool.or_false, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true,
    reduceCtorEq, RuntimeOp.partialApply.injEq, RuntimeOp.closureMatches.injEq,
    RuntimeOp.closureProj.injEq, hpm, Nat.zero_ne_one,
    and_false, false_and, true_and, false_or, ↓reduceIte]
  rfl

/-- Every collected runtime operation for the pair program satisfies the semantic ABI. -/
theorem pair_wellFormed : operations.all RuntimeOp.abiWellFormed = true := by
  decide +kernel

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
