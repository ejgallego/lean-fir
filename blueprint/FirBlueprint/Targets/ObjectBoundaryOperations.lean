import FirBlueprint.Targets.ObjectBoundaryDispatch
import Std.Data.HashSet.Lemmas

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- First-use runtime operation table for the two-function object-boundary program.
Underapplication targets carry `kind s.taggedBinder` as their result ABI, so a
tagged result binder introduces a distinct `partialApply` import for `project`
after the initial `tobject` capture, yielding 9 imports instead of 8. -/
def operations (s : Shape) : Array RuntimeOp :=
  if s.taggedBinder then
    #[partialOp `project,
      .closureMatches `project 2 0,
      .partialApply `project 2 1 #[.tobject] .tagged,
      .closureMatches `project 2 1,
      fieldOp `project,
      .closureMatches `main 2 0,
      .partialApply `main 2 1 #[.tobject] .tagged,
      .closureMatches `main 2 1,
      fieldOp `main]
  else
    #[partialOp `project,
      .closureMatches `project 2 0,
      .closureMatches `project 2 1,
      fieldOp `project,
      .closureMatches `main 2 0,
      partialOp `main,
      .closureMatches `main 2 1,
      fieldOp `main]

/-- Exact first-use runtime operation order collected from the two lowered functions. -/
theorem collected (s : Shape) :
    collectRuntimeOps #[s.targetRow, s.callerRow] = s.operations := by
  have hpm : (`project : Lean.Name) ≠ `main := by decide
  rw [callerRow, s.callCode_eq_dispatch]
  rcases s with ⟨tp, tb⟩
  cases tb <;>
    simp only [targetRow, projectRow, entryRow, branchesFor, operations, kind,
      partialOp, fieldOp,
      List.cons_append, List.nil_append,
      collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, collectInstruction,
      Std.HashSet.contains_insert, Std.HashSet.contains_emptyWithCapacity,
      Bool.or_false, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true,
      reduceCtorEq, RuntimeOp.partialApply.injEq, RuntimeOp.closureMatches.injEq,
      RuntimeOp.closureProj.injEq, hpm, Nat.zero_ne_one,
      and_false, false_and, true_and, false_or, ↓reduceIte] <;>
    rfl

/-- Every collected runtime operation for the object-boundary program satisfies
the semantic ABI. -/
theorem operations_wellFormed (s : Shape) :
    s.operations.all RuntimeOp.abiWellFormed = true := by
  rcases s with ⟨_, tb⟩
  cases tb <;> cbv

/-- Exact import count for the object-boundary program: 8 for a `tobject` binder,
9 for a `tagged` binder. -/
theorem operations_size (s : Shape) :
    s.operations.size = if s.taggedBinder then 9 else 8 := by
  rcases s with ⟨_, tb⟩
  cases tb <;> rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
