import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairOperationOrder

/-! Runtime-operation collection over the shared dispatch-and-return tail of
`entryRow`. Modularizing by a single runtime call and a single `branches` block
avoids case-splitting across all eight call sites. -/

open Fir.LeanIR.InterpreterExamples Fir.Wasm
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem collectInstruction_runtimeCall
    (st : Array RuntimeOp × Std.HashSet RuntimeOp) (op : RuntimeOp)
    (hop : op.abiWellFormed = true) :
    (st.1.all RuntimeOp.abiWellFormed = true →
      (collectInstruction st (.call (.runtime op))).1.all
        RuntimeOp.abiWellFormed = true) ∧
    (collectInstruction st (.call (.runtime op))).1.size ≤ st.1.size + 1 := by
  simp only [collectInstruction]
  split
  · exact ⟨id, Nat.le_succ _⟩
  · refine ⟨fun hwf => ?_, ?_⟩
    · simp only [Array.all_push, hwf, hop, Bool.and_self]
    · simp only [Array.size_push, Nat.le_refl]

private theorem collectBranches
    (name : Lean.Name) (rest : List Instruction) (k : Nat)
    (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hrest : ∀ s : Array RuntimeOp × Std.HashSet RuntimeOp,
      (s.1.all RuntimeOp.abiWellFormed = true →
        (rest.foldl collectInstruction s).1.all RuntimeOp.abiWellFormed = true) ∧
      (rest.foldl collectInstruction s).1.size ≤ s.1.size + k) :
    (st.1.all RuntimeOp.abiWellFormed = true →
      ((branches name rest).foldl collectInstruction st).1.all
        RuntimeOp.abiWellFormed = true) ∧
    ((branches name rest).foldl collectInstruction st).1.size ≤ st.1.size + (k + 4) := by
  have hfold :
      (branches name rest).foldl collectInstruction st =
        rest.foldl collectInstruction
          (collectInstruction
            (collectInstruction
              (collectInstruction
                (collectInstruction st (.call (.runtime (.closureMatches name 2 0))))
                (.call (.runtime (partialOp name))))
              (.call (.runtime (.closureMatches name 2 1))))
            (.call (.runtime (fieldOp name)))) := by
    simp only [branches, List.foldl_cons, List.foldl_nil, collectInstruction]
  rw [hfold]
  have h1 := collectInstruction_runtimeCall st (.closureMatches name 2 0) rfl
  set st1 := collectInstruction st (.call (.runtime (.closureMatches name 2 0)))
  have h2 := collectInstruction_runtimeCall st1 (partialOp name) rfl
  set st2 := collectInstruction st1 (.call (.runtime (partialOp name)))
  have h3 := collectInstruction_runtimeCall st2 (.closureMatches name 2 1) rfl
  set st3 := collectInstruction st2 (.call (.runtime (.closureMatches name 2 1)))
  have h4 := collectInstruction_runtimeCall st3 (fieldOp name) rfl
  set st4 := collectInstruction st3 (.call (.runtime (fieldOp name)))
  have h5 := hrest st4
  exact ⟨fun hwf => h5.1 (h4.1 (h3.1 (h2.1 (h1.1 hwf)))), by omega⟩

/-- Collecting runtime operations across `dispatch ++ [.localSet r, .localGet r, .ret]`
preserves semantic ABI well-formedness of collected operations and increases
the collected array size by at most `8` (four runtime calls per dispatch branch). -/
theorem collect_tail
    (st : Array RuntimeOp × Std.HashSet RuntimeOp) :
    (st.1.all RuntimeOp.abiWellFormed = true →
      ((dispatch ++ [Instruction.localSet r, .localGet r, .ret]).foldl
        Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).1.all
          RuntimeOp.abiWellFormed = true) ∧
    ((dispatch ++ [Instruction.localSet r, .localGet r, .ret]).foldl
      Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st).1.size ≤ st.1.size + 8 := by
  have htail :
      (dispatch ++ [Instruction.localSet r, .localGet r, .ret]).foldl collectInstruction st =
        (branches `project (branches `main [.unreachable])).foldl collectInstruction st := by
    simp only [dispatch, List.foldl_append, List.foldl_cons, List.foldl_nil, collectInstruction]
  rw [htail]
  have hUnreach : ∀ s : Array RuntimeOp × Std.HashSet RuntimeOp,
      (s.1.all RuntimeOp.abiWellFormed = true →
        ([Instruction.unreachable].foldl collectInstruction s).1.all
          RuntimeOp.abiWellFormed = true) ∧
      ([Instruction.unreachable].foldl collectInstruction s).1.size ≤ s.1.size + 0 := by
    intro s
    simp only [List.foldl_cons, List.foldl_nil, collectInstruction, Nat.add_zero]
    exact ⟨id, Nat.le_refl _⟩
  exact collectBranches `project (branches `main [.unreachable]) 4 st
    (fun s => collectBranches `main [.unreachable] 0 s hUnreach)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
