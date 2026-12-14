import FirBlueprint.Targets.PairOperationOrder
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairProgramReturn
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


variable (q : Invocation)

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

/-- The projection contributes no runtime operations. The leading
capture is the sole import when collection reaches the count prefix. -/
theorem collection_split :
    ∃ st : Array RuntimeOp × Std.HashSet RuntimeOp,
      st.1 = #[partialOp `project] ∧
      collectRuntimeOps #[projectRow q.first, entryRow q.steps] =
        ((PairProgram.dispatch ++ ([.localSet r, .localGet r, .ret] : List Fir.Wasm.Instruction)).foldl collectInstruction
          ((countCode q.steps).foldl collectInstruction st)).1 := by
  let st : Array RuntimeOp × Std.HashSet RuntimeOp :=
    collectInstruction (#[], Std.HashSet.emptyWithCapacity 2)
      (.call (.runtime (partialOp `project)))
  refine ⟨st, ?_, ?_⟩
  · simp [st, collectInstruction]
  · simp only [projectRow, entryRow, collectRuntimeOps, collectRuntimeOpsFrom,
      ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, List.foldl_append,
      List.cons_append, List.nil_append, collectInstruction, st]
    rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
