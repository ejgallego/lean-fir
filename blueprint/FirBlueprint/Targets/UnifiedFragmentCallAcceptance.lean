import FirBlueprint.Targets.UnifiedFragmentImportAcceptance

open Lean Fir.Wasm
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment

/-- Runtime calls in a lexical instruction subtree, including both arms of a test. -/
def runtimeCalls : Instruction → List RuntimeOp
  | .call (.runtime op) => [op]
  | .block _ body | .loop _ body => body.flatMap runtimeCalls
  | .ifElse yes no => yes.flatMap runtimeCalls ++ no.flatMap runtimeCalls
  | _ => []
termination_by i => sizeOf i
decreasing_by all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp_wf; omega

private abbrev OpState := Array RuntimeOp × Std.HashSet RuntimeOp

private def AccountsFor (st : OpState) := ∀ op, st.2.contains op = true ↔ op ∈ st.1

private def Covers (st next : OpState) (calls : List RuntimeOp) : Prop :=
  AccountsFor next ∧ ∀ op, op ∈ st.1 ∨ op ∈ calls → op ∈ next.1

private theorem coversNil {st} (h : AccountsFor st) : Covers st st [] :=
  ⟨h, fun op mem => by simpa using mem⟩

private theorem Covers.append {st a b xs ys} (first : Covers st a xs)
    (last : Covers a b ys) : Covers st b (xs ++ ys) := by
  refine ⟨last.1, fun op h => ?_⟩
  rcases h with old | mem
  · exact last.2 op (.inl (first.2 op (.inl old)))
  · rcases List.mem_append.mp mem with x | y
    · exact last.2 op (.inl (first.2 op (.inr x)))
    · exact last.2 op (.inr y)

private theorem coversList {α : Type} (f : OpState → α → OpState) (calls : α → List RuntimeOp)
    (xs : List α) (step : ∀ x ∈ xs, ∀ st, AccountsFor st → Covers st (f st x) (calls x))
    (st : OpState) (h : AccountsFor st) : Covers st (xs.foldl f st) (xs.flatMap calls) := by
  induction xs generalizing st with
  | nil => exact coversNil h
  | cons x xs ih =>
    have head := step x (.head _) st h
    exact head.append (ih (fun y mem => step y (.tail _ mem)) _ head.1)

private theorem coversInstruction (i : Instruction) (st : OpState) (h : AccountsFor st) :
    Covers st (collectInstruction st i) (runtimeCalls i) := by
  cases i
  case call target =>
    cases target with
    | declaration => simpa only [collectInstruction, runtimeCalls] using coversNil h
    | runtime op =>
      rw [collectInstruction, runtimeCalls]
      split
      · rename_i present
        exact ⟨h, fun x m => m.elim id (fun e => List.mem_singleton.mp e ▸ (h op).mp present)⟩
      · refine ⟨fun x => ?_, fun x m => Array.mem_push.mpr (m.imp_right List.mem_singleton.mp)⟩
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, h, Array.mem_push, beq_iff_eq]
        exact or_comm.trans (or_congr Iff.rfl eq_comm)
  case block label body =>
    rw [collectInstruction, runtimeCalls]
    exact coversList _ _ body (fun x mem => coversInstruction x) st h
  case loop label body =>
    rw [collectInstruction, runtimeCalls]
    exact coversList _ _ body (fun x mem => coversInstruction x) st h
  case ifElse yes no =>
    rw [collectInstruction, runtimeCalls]
    have first := coversList _ _ yes (fun x mem => coversInstruction x) st h
    exact first.append (coversList _ _ no (fun x mem => coversInstruction x) _ first.1)
  all_goals simpa only [collectInstruction, runtimeCalls] using coversNil h
termination_by sizeOf i
decreasing_by all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp_wf; omega

/-- Every runtime call in every emitted function appears in the module's
first-use-ordered runtime import prefix. -/
theorem mem_collectRuntimeOps {fns : Array Function} {fn : Function} (member : fn ∈ fns)
    {op : RuntimeOp} (used : op ∈ fn.body.flatMap runtimeCalls) : op ∈ collectRuntimeOps fns := by
  let st : OpState := (#[], Std.HashSet.emptyWithCapacity fns.size)
  have init : AccountsFor st := by intro x; simp [st]
  have coverage := coversList (fun st (fn : Function) => fn.body.foldl collectInstruction st)
    (fun fn => fn.body.flatMap runtimeCalls) fns.toList
    (fun fn _ s h => coversList _ _ fn.body (fun i _ => coversInstruction i) s h) st init
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, Array.size_empty, Nat.zero_add]
  exact coverage.2 op (.inr (List.mem_flatMap.mpr ⟨fn, Array.mem_toList_iff.mpr member, used⟩))

end FirBlueprint.Targets.UnifiedFragment
