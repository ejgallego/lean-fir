import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairRuntimeMembers
import Std.Data.HashSet.Lemmas

/-! Exact closure dispatch and closure descriptor tables for `q.symbolicModule`
across arbitrary reference-count schedules. Count operations contribute neither
a closure target nor a capture descriptor, so both tables depend only on the
fixed capture and dispatch skeleton in first-use order. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)
open private stepOp collectRuntimeList CollectorAligned
  collectorAligned_collectInstruction_runtime collectRuntimeOps_pair_eq
  from FirBlueprint.Targets.PairRuntimeMembers

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private def pushUniqueOpt [BEq α] (extract : RuntimeOp → Option α)
    (acc : Array α) (op : RuntimeOp) : Array α :=
  match extract op with
  | none => acc
  | some x => if acc.contains x then acc else acc.push x

private theorem contains_push_of_contains [BEq α] {acc : Array α} {x y : α}
    (h : acc.contains x = true) :
    (acc.push y).contains x = true := by
  simp only [Array.contains] at h ⊢
  simp only [Array.any_push, h, Bool.true_or]

private theorem contains_push_self [BEq α] {acc : Array α} {x : α}
    (hRefl : (x == x) = true) :
    (acc.push x).contains x = true := by
  simp only [Array.contains, Array.any_push, hRefl, Bool.or_true]

private theorem contains_pushUniqueOpt_of_contains [BEq α]
    (extract : RuntimeOp → Option α) {acc : Array α} {op : RuntimeOp} {x : α}
    (h : acc.contains x = true) :
    (pushUniqueOpt extract acc op).contains x = true := by
  unfold pushUniqueOpt
  cases extract op with
  | none => exact h
  | some y =>
      by_cases hy : acc.contains y = true
      · simp [hy, h]
      · simp [hy, contains_push_of_contains h]

private theorem contains_pushUniqueOpt_self [BEq α]
    (extract : RuntimeOp → Option α) {acc : Array α} {op : RuntimeOp} {x : α}
    (hExt : extract op = some x) (hRefl : (x == x) = true) :
    (pushUniqueOpt extract acc op).contains x = true := by
  unfold pushUniqueOpt
  rw [hExt]
  by_cases hx : acc.contains x = true
  · simp [hx]
  · simp [hx, contains_push_self hRefl]

private theorem contains_foldl_pushUniqueOpt_of_contains [BEq α]
    (extract : RuntimeOp → Option α) (ops : List RuntimeOp)
    {acc : Array α} {x : α} (h : acc.contains x = true) :
    (ops.foldl (pushUniqueOpt extract) acc).contains x = true := by
  induction ops generalizing acc with
  | nil => exact h
  | cons _ _ ih =>
      exact ih (contains_pushUniqueOpt_of_contains extract h)

private theorem contains_foldl_pushUniqueOpt_of_mem [BEq α]
    (extract : RuntimeOp → Option α) (ops : List RuntimeOp)
    {acc : Array α} {op : RuntimeOp} {x : α}
    (hMem : op ∈ ops) (hExt : extract op = some x) (hRefl : (x == x) = true) :
    (ops.foldl (pushUniqueOpt extract) acc).contains x = true := by
  induction ops generalizing acc with
  | nil => nomatch hMem
  | cons _ rest ih =>
      rcases List.mem_cons.mp hMem with rfl | hRest
      · exact contains_foldl_pushUniqueOpt_of_contains extract rest
          (contains_pushUniqueOpt_self extract hExt hRefl)
      · exact ih hRest

private theorem pushUniqueOpt_of_contains [BEq α] (extract : RuntimeOp → Option α)
    {acc : Array α} {r : RuntimeOp}
    (h : ∀ x, extract r = some x → acc.contains x = true) :
    pushUniqueOpt extract acc r = acc := by
  unfold pushUniqueOpt
  cases hExt : extract r with
  | none => rfl
  | some x => simp [h x hExt]

private theorem foldl_pushUniqueOpt_collectInstruction [BEq α]
    (extract : RuntimeOp → Option α)
    (hRefl : ∀ x : α, (x == x) = true)
    {state : Array RuntimeOp × Std.HashSet RuntimeOp}
    (hAligned : CollectorAligned state) (r : RuntimeOp) :
    (collectInstruction state (.call (.runtime r))).1.foldl (pushUniqueOpt extract) #[] =
      pushUniqueOpt extract (state.1.foldl (pushUniqueOpt extract) #[]) r := by
  unfold collectInstruction
  by_cases hc : state.2.contains r = true
  · rw [ite_eq_left hc]
    have hMem : r ∈ state.1.toList := Array.mem_toList_iff.mpr (hAligned r hc)
    symm
    apply pushUniqueOpt_of_contains
    intro x hExt
    rw [← Array.foldl_toList]
    exact contains_foldl_pushUniqueOpt_of_mem extract state.1.toList hMem hExt (hRefl x)
  · rw [ite_eq_right hc, Array.foldl_push]

private theorem foldl_pushUniqueOpt_collectRuntimeList [BEq α]
    (extract : RuntimeOp → Option α)
    (hRefl : ∀ x : α, (x == x) = true)
    (ops : List RuntimeOp) {state : Array RuntimeOp × Std.HashSet RuntimeOp}
    (hAligned : CollectorAligned state) :
    (collectRuntimeList ops state).1.foldl (pushUniqueOpt extract) #[] =
      ops.foldl (pushUniqueOpt extract) (state.1.foldl (pushUniqueOpt extract) #[]) := by
  induction ops generalizing state with
  | nil => rfl
  | cons r rest ih =>
      have hStep :
          collectRuntimeList (r :: rest) state =
            collectRuntimeList rest (collectInstruction state (.call (.runtime r))) := rfl
      rw [hStep, List.foldl_cons, ih (collectorAligned_collectInstruction_runtime hAligned),
        foldl_pushUniqueOpt_collectInstruction extract hRefl hAligned r]

private theorem foldl_pushUniqueOpt_map_stepOp [BEq α]
    (extract : RuntimeOp → Option α)
    (hNone : ∀ s : Bool × Nat, extract (stepOp s) = none)
    (steps : List (Bool × Nat)) (acc : Array α) :
    (steps.map stepOp).foldl (pushUniqueOpt extract) acc = acc := by
  induction steps generalizing acc with
  | nil => rfl
  | cons s _ ih =>
      simp only [List.map_cons, List.foldl_cons, pushUniqueOpt, hNone s]
      exact ih acc

private theorem collectorAligned_empty :
    CollectorAligned (#[], Std.HashSet.emptyWithCapacity 2) := by
  intro _ h
  simp [Std.HashSet.contains_emptyWithCapacity] at h

private theorem stepOp_closureTarget (s : Bool × Nat) :
    (stepOp s).closureTarget? = none := by
  unfold stepOp
  cases s.1 <;> rfl

private theorem stepOp_closureDescriptor (s : Bool × Nat) :
    (stepOp s).closureDescriptor? = none := by
  unfold stepOp
  cases s.1 <;> rfl

private theorem array_foldl_congr {f g : β → α → β} (h : ∀ b a, f b a = g b a)
    (init : β) (xs : Array α) :
    xs.foldl f init = xs.foldl g init := by
  have hfg : f = g := funext fun b => funext (h b)
  rw [hfg]

private theorem collectClosureDispatch_eq (ops : Array RuntimeOp) :
    collectClosureDispatch ops = ops.foldl (pushUniqueOpt RuntimeOp.closureTarget?) #[] := by
  unfold collectClosureDispatch
  apply array_foldl_congr
  intro _ op
  unfold pushUniqueOpt
  cases op.closureTarget? <;> rfl

private theorem collectClosureDescriptors_eq (ops : Array RuntimeOp) :
    collectClosureDescriptors ops =
      ops.foldl (pushUniqueOpt RuntimeOp.closureDescriptor?) #[] := by
  unfold collectClosureDescriptors
  apply array_foldl_congr
  intro _ op
  unfold pushUniqueOpt
  cases op.closureDescriptor? <;> rfl

variable (q : Invocation)

/-- For any reference-count schedule, the lowered pair module's closure dispatch
table is exactly `#[`project, `main]` in first-use order. -/
theorem symbolicModule_closureDispatch :
    q.symbolicModule.closureDispatch = #[`project, `main] := by
  simp only [symbolicModule, collectClosureDispatch_eq]
  rw [collectRuntimeOps_pair_eq,
    foldl_pushUniqueOpt_collectRuntimeList RuntimeOp.closureTarget?
      beq_self_eq_true _ collectorAligned_empty]
  simp only [Array.foldl_empty, List.foldl_cons, List.foldl_append,
    foldl_pushUniqueOpt_map_stepOp RuntimeOp.closureTarget? stepOp_closureTarget]
  cbv

/-- For any reference-count schedule, the lowered pair module's closure capture
descriptor table is exactly `#[#[.tobject]]`. -/
theorem symbolicModule_closureDescriptors :
    q.symbolicModule.closureDescriptors = #[#[.tobject]] := by
  simp only [symbolicModule, collectClosureDescriptors_eq]
  rw [collectRuntimeOps_pair_eq,
    foldl_pushUniqueOpt_collectRuntimeList RuntimeOp.closureDescriptor?
      beq_self_eq_true _ collectorAligned_empty]
  simp only [Array.foldl_empty, List.foldl_cons, List.foldl_append,
    foldl_pushUniqueOpt_map_stepOp RuntimeOp.closureDescriptor? stepOp_closureDescriptor]
  cbv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
