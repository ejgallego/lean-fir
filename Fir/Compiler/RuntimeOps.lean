module

public import Fir.Compiler.Coverage
public import Fir.Wasm.RuntimeOpLaws

/-!
# Runtime calls in generated code

The collector scans nested branches as well as top-level code. Its hash
set only suppresses calls already represented in the ordered array. The
tail-call pass retains that array from the original function bodies.
-/

@[expose] public section

namespace Fir.Compiler.Coverage

open Fir.Wasm Fir.LeanIR

private abbrev IndexState := Array RuntimeOp × Std.HashSet RuntimeOp
private abbrev visit := collectRuntimeOpsFrom.collectInstruction

private def Indexed (s : IndexState) : Prop :=
  ∀ op ∈ s.2, op ∈ s.1

private def Extends (s t : IndexState) : Prop :=
  Indexed t ∧ ∀ op ∈ s.1, op ∈ t.1

private theorem Extends.trans {s t u : IndexState} (h : Extends s t) (g : Extends t u) :
    Extends s u :=
  ⟨g.1, fun op seen => g.2 op (h.2 op seen)⟩

private theorem list_extends {α : Type} {f : IndexState → α → IndexState}
    {s : IndexState} {xs : List α} (ok : Indexed s)
    (each : ∀ i ∈ xs, ∀ t, Indexed t → Extends t (f t i)) :
    Extends s (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact ⟨ok, fun _ seen => seen⟩
  | cons x xs ih =>
    have step := each x List.mem_cons_self s ok
    exact step.trans (ih step.1 (fun i h => each i (List.mem_cons_of_mem _ h)))

private theorem visit_extends (i : Instruction) (s : IndexState) (ok : Indexed s) :
    Extends s (visit s i) := by
  rw [visit, collectRuntimeOpsFrom.collectInstruction.eq_def]
  generalize hi : i = current
  split
  · split
    · exact ⟨ok, fun _ seen => seen⟩
    · constructor
      · intro op member
        rcases Std.HashSet.mem_insert.mp member with eq | old
        · exact Array.mem_push.mpr (.inr (beq_iff_eq.mp eq).symm)
        · exact Array.mem_push.mpr (.inl (ok op old))
      · exact fun _ old => Array.mem_push.mpr (.inl old)
  · exact list_extends ok fun j _ => visit_extends j
  · exact list_extends ok fun j _ => visit_extends j
  · rename_i yes no
    have left := list_extends (xs := yes) ok (f := visit) fun j _ => visit_extends j
    exact left.trans (list_extends left.1 fun j _ => visit_extends j)
  · exact ⟨ok, fun _ seen => seen⟩
termination_by sizeOf i
decreasing_by
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    subst i
    simp_wf
    omega

private theorem fold_indexed {xs : List Instruction} {s : IndexState} (ok : Indexed s) :
    Extends s (xs.foldl visit s) :=
  list_extends ok fun j _ => visit_extends j

private theorem fold_contains {α : Type} {f : IndexState → α → IndexState}
    {s : IndexState} {xs : List α} {x : α} {op : RuntimeOp} (ok : Indexed s)
    (each : ∀ i t, Indexed t → Extends t (f t i))
    (mem : x ∈ xs)
    (hit : ∀ t, Indexed t → op ∈ (f t x).1) :
    op ∈ (xs.foldl f s).1 := by
  obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp mem
  rw [List.foldl_append, List.foldl_cons]
  have before := (list_extends (xs := left) (f := f) ok fun i _ => each i).1
  have after_ := (each x _ before).1
  exact (list_extends after_ fun i _ => each i).2 op (hit _ before)

/-- A code fragment emitted contiguously in a body, possibly under
structured control. Either arm of a conditional contributes to the table. -/
inductive Fragment (code : List Instruction) : List Instruction → Prop where
  | here (left right : List Instruction) : Fragment code (left ++ code ++ right)
  | block {xs id body} : Instruction.block id body ∈ xs → Fragment code body → Fragment code xs
  | loop {xs id body} : Instruction.loop id body ∈ xs → Fragment code body → Fragment code xs
  | yes {xs yes no} : Instruction.ifElse yes no ∈ xs → Fragment code yes → Fragment code xs
  | no {xs yes no} : Instruction.ifElse yes no ∈ xs → Fragment code no → Fragment code xs

private theorem Fragment.collected {s : IndexState} {code xs : List Instruction}
    {op : RuntimeOp} (where_ : Fragment code xs)
    (call : Instruction.call (.runtime op) ∈ code) (ok : Indexed s) :
    op ∈ (xs.foldl visit s).1 := by
  induction where_ generalizing s with
  | here left right =>
    apply fold_contains ok visit_extends (x := .call (.runtime op)) (by simp [call])
    intro t valid
    rw [visit, collectRuntimeOpsFrom.collectInstruction.eq_def]
    simp only
    split
    · rename_i h
      exact valid op (Std.HashSet.mem_iff_contains.mpr h)
    · exact Array.mem_push.mpr (.inr rfl)
  | block mem _ ih | loop mem _ ih =>
    apply fold_contains ok visit_extends mem
    intro t valid
    rw [visit, collectRuntimeOpsFrom.collectInstruction.eq_def]
    exact ih valid
  | @yes xs yes no mem _ ih =>
    apply fold_contains ok visit_extends mem
    intro t valid
    rw [visit, collectRuntimeOpsFrom.collectInstruction.eq_def]
    exact (fold_indexed (xs := no) (fold_indexed (xs := yes) valid).1).2 op (ih valid)
  | @no xs yes no mem _ ih =>
    apply fold_contains ok visit_extends mem
    intro t valid
    rw [visit, collectRuntimeOpsFrom.collectInstruction.eq_def]
    exact ih (fold_indexed (xs := yes) valid).1

theorem collectRuntimeOps_indexed {functions : Array Fir.Wasm.Function}
    {fn : Fir.Wasm.Function} {code : List Instruction} {op : RuntimeOp}
    (member : fn ∈ functions) (inside : Fragment code fn.body)
    (call : Instruction.call (.runtime op) ∈ code) :
    op ∈ collectRuntimeOps functions := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  apply fold_contains _ _ (show fn ∈ functions.toList from by simpa using member)
  · exact fun _ ok => inside.collected call ok
  · intro op h
    exact (Std.HashSet.not_mem_emptyWithCapacity h).elim
  · exact fun _ _ ok => fold_indexed ok

/-- The original body is the source of the table even when the emitter
has rewritten the containing function to use a loop. -/
theorem lowerWithTailCalls_indexed {program : ImpureProgram} {raw out : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {code : List Instruction}
    (before : Fir.Wasm.lower program = .ok raw)
    (lowered : Contract.lowerWithTailCalls program = .ok out)
    (member : fn ∈ raw.functions) (inside : Fragment code fn.body) :
    ∀ op, Instruction.call (.runtime op) ∈ code → op ∈ out.runtimeOperations := by
  obtain ⟨source, ok, _, _, _, table, _⟩ := lowerWithTailCalls_preserves_module_tables lowered
  rw [before] at ok
  cases ok
  obtain ⟨_, _, opsEq⟩ := (lower_success_field_equations before).2.2.1
  rw [table, opsEq]
  exact fun _ h => mem_addDeclaredCacheOps_of_mem (collectRuntimeOps_indexed member inside h)

end Fir.Compiler.Coverage
