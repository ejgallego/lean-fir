import FirBlueprint.Targets.PairCountCollection
import FirBlueprint.Targets.PairTailCollection
import FirBlueprint.Targets.PairCollectionSplit
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairProgramReturn
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


variable (q : Invocation)

/-- The ceiling counts one initial import, one per scheduled operation
and eight candidates in the two dispatch branches. Duplicates may reduce it. -/
theorem collected_bounds :
    let ops := collectRuntimeOps #[projectRow q.first, entryRow q.steps]
    ops.all RuntimeOp.abiWellFormed = true ∧ ops.size ≤ q.steps.length + 9 := by
  obtain ⟨st, initial, whole⟩ := q.collection_split
  have good : st.1.all RuntimeOp.abiWellFormed = true := by rw [initial]; decide +kernel
  have one : st.1.size = 1 := by rw [initial]; rfl
  obtain ⟨valid, size⟩ := collect_tail ((countCode q.steps).foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st)
  have countBound := countCode_collectInstruction_size_le q.steps st
  dsimp only
  rw [whole]
  exact ⟨valid (countCode_collectInstruction_abiWellFormed q.steps st good), by omega⟩

/-- No pipeline acceptance hypothesis is needed to obtain the lowered
symbolic module or its import bound. -/
theorem lowered_schedule :
    lowerSupported q.source = .ok q.symbolicModule ∧
    q.symbolicModule.imports.size ≤ q.steps.length + 9 := by
  obtain ⟨valid, size⟩ := q.collected_bounds
  exact ⟨q.lowered valid, by simpa [symbolicModule] using size⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
