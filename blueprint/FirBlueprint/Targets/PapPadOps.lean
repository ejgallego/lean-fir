import FirBlueprint.Targets.PapTargetPair
import FirTalos.ConcreteRuntimeAlignment
import Std.Data.HashSet.Lemmas

open Lean Fir.Wasm
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation

private def StateEquiv (s₁ s₂ : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  s₁.1 = s₂.1 ∧ ∀ op, s₁.2.contains op = s₂.2.contains op

mutual

private theorem collectInstruction_stateEquiv
    {s₁ s₂ : Array RuntimeOp × Std.HashSet RuntimeOp}
    (h : StateEquiv s₁ s₂) (instr : Fir.Wasm.Instruction) :
    StateEquiv (collectInstruction s₁ instr) (collectInstruction s₂ instr) := by
  cases instr with
  | call target =>
      cases target with
      | declaration _ =>
          simp only [collectInstruction]
          exact h
      | runtime op =>
          simp only [collectInstruction]
          have hmem := h.2 op
          cases hc : s₁.2.contains op with
          | true =>
              have hc₂ : s₂.2.contains op = true := hmem.symm.trans hc
              simp only [hc₂, ↓reduceIte]
              exact h
          | false =>
              have hc₂ : s₂.2.contains op = false := hmem.symm.trans hc
              simp only [hc₂, Bool.false_eq_true, ↓reduceIte]
              refine ⟨congrArg (·.push op) h.1, ?_⟩
              intro x
              simp only [Std.HashSet.contains_insert, h.2 x]
  | block _ body =>
      simp only [collectInstruction]
      exact foldl_collectInstruction_stateEquiv h body
  | loop _ body =>
      simp only [collectInstruction]
      exact foldl_collectInstruction_stateEquiv h body
  | ifElse thenBody elseBody =>
      simp only [collectInstruction]
      exact foldl_collectInstruction_stateEquiv
        (foldl_collectInstruction_stateEquiv h thenBody) elseBody
  | _ =>
      simp only [collectInstruction]
      exact h
termination_by sizeOf instr

private theorem foldl_collectInstruction_stateEquiv
    {s₁ s₂ : Array RuntimeOp × Std.HashSet RuntimeOp}
    (h : StateEquiv s₁ s₂) (instrs : List Fir.Wasm.Instruction) :
    StateEquiv (instrs.foldl collectInstruction s₁) (instrs.foldl collectInstruction s₂) := by
  cases instrs with
  | nil => exact h
  | cons instr rest =>
      simp only [List.foldl_cons]
      exact foldl_collectInstruction_stateEquiv (collectInstruction_stateEquiv h instr) rest
termination_by sizeOf instrs

end

private theorem stateEquiv_empty (m n : Nat) :
    StateEquiv (#[], Std.HashSet.emptyWithCapacity m) (#[], Std.HashSet.emptyWithCapacity n) := by
  refine ⟨rfl, ?_⟩
  intro op
  simp only [Std.HashSet.contains_emptyWithCapacity]

private theorem foldl_projectRow_body (first : Bool)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) :
    (projectRow first).body.foldl collectInstruction state = state := by
  simp only [projectRow, List.foldl_cons, List.foldl_nil, collectInstruction]

private theorem foldl_noOps_eq (fs : List Fir.Wasm.Function)
    (hNoOps : ∀ f ∈ fs, ∀ s, f.body.foldl collectInstruction s = s)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) :
    fs.foldl (fun s f => f.body.foldl collectInstruction s) state = state := by
  induction fs generalizing state with
  | nil => rfl
  | cons f rest ih =>
      simp only [List.foldl_cons]
      rw [hNoOps f List.mem_cons_self state]
      exact ih (fun g hg => hNoOps g (List.mem_cons_of_mem f hg)) state

private theorem foldl_projSuffix_eq (first : Bool) (extras : List (Name × Bool))
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) :
    (extras.map (fun (e : Name × Bool) => { projectRow e.2 with name := e.1 }) ++
        [projectRow first]).foldl
        (fun s (f : Fir.Wasm.Function) => f.body.foldl collectInstruction s) state = state := by
  apply foldl_noOps_eq
  intro f hf s
  rcases List.mem_append.mp hf with hExtra | hLast
  · rcases List.mem_map.mp hExtra with ⟨e, _, rfl⟩
    exact foldl_projectRow_body e.2 s
  · rcases List.mem_singleton.mp hLast with rfl
    exact foldl_projectRow_body first s

private theorem collectRuntimeOps_of_list_eq (fs : List Fir.Wasm.Function) :
    collectRuntimeOps fs.toArray =
      (fs.foldl (fun s f => f.body.foldl collectInstruction s)
        (#[], Std.HashSet.emptyWithCapacity fs.length)).1 := by
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList]
  simp only [List.foldl_nil, List.size_toArray, List.length_nil, Nat.zero_add]

/-- Appending renamed return projections and a final `projectRow` after an arbitrary
entry function preserves the collected runtime operations of `#[entry]`. -/
theorem collectRuntimeOps_entry_pad_eq_single
    (entry : Fir.Wasm.Function) (first : Bool) (extras : List (Name × Bool)) :
    collectRuntimeOps
        (entry :: (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++
          [projectRow first])).toArray =
      collectRuntimeOps #[entry] := by
  rw [collectRuntimeOps_of_list_eq]
  change ((entry :: (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++
      [projectRow first])).foldl (fun s f => f.body.foldl collectInstruction s)
      (#[], Std.HashSet.emptyWithCapacity _)).1 =
    collectRuntimeOps [entry].toArray
  rw [collectRuntimeOps_of_list_eq]
  simp only [List.foldl_cons, List.foldl_nil, foldl_projSuffix_eq]
  exact (foldl_collectInstruction_stateEquiv (stateEquiv_empty _ _) entry.body).1

/-- Prepending `projectRow first` before an arbitrary entry function preserves
the collected runtime operations of `#[entry]`. -/
theorem collectRuntimeOps_projectRow_cons
    (first : Bool) (entry : Fir.Wasm.Function) :
    collectRuntimeOps #[projectRow first, entry] = collectRuntimeOps #[entry] := by
  rw [collectRuntimeOps_of_list_eq, collectRuntimeOps_of_list_eq]
  simp only [List.foldl_cons, List.foldl_nil, foldl_projectRow_body]
  exact (foldl_collectInstruction_stateEquiv (stateEquiv_empty _ _) entry.body).1

/-- For any entry function `entry`, appending renamed return projections and a
final `projectRow first` collects the exact same runtime operations as
`#[projectRow first, entry]`. -/
theorem collectRuntimeOps_entry_pad_eq
    (entry : Fir.Wasm.Function) (first : Bool) (extras : List (Name × Bool)) :
    collectRuntimeOps
        (entry :: (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++
          [projectRow first])).toArray =
      collectRuntimeOps #[projectRow first, entry] := by
  rw [collectRuntimeOps_entry_pad_eq_single, collectRuntimeOps_projectRow_cons]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
