import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PapScanImports
import FirBlueprint.Targets.PairScheduleTables
import FirBlueprint.Targets.PairRuntimeMembers

/-! Exact closure dispatch and closure descriptor tables for `pairModule q`
across arbitrary reference-count schedules. Because `pairDispatch` omits `main`
and count operations contribute neither a closure target nor a capture
descriptor, the dispatch table collapses to `#[`project]` while the descriptor
table remains `#[#[.tobject]]`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open private stepOp collectRuntimeList from FirBlueprint.Targets.PairRuntimeMembers
open private collectRuntimeOps_pairModule_eq from FirBlueprint.Targets.PapScanImports

open private pushUniqueOpt foldl_pushUniqueOpt_collectRuntimeList
  foldl_pushUniqueOpt_map_stepOp collectorAligned_empty
  stepOp_closureTarget stepOp_closureDescriptor
  collectClosureDispatch_eq collectClosureDescriptors_eq
  from FirBlueprint.Targets.PairScheduleTables

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- For any reference-count schedule, the filtered pair module's closure dispatch
table is unconditionally `#[`project]`. -/
theorem pairModule_closureDispatch (q : PairProgram.Invocation) :
    (pairModule q).closureDispatch = #[`project] := by
  simp only [pairModule, collectClosureDispatch_eq]
  rw [collectRuntimeOps_pairModule_eq,
    foldl_pushUniqueOpt_collectRuntimeList RuntimeOp.closureTarget?
      beq_self_eq_true _ collectorAligned_empty]
  simp only [Array.foldl_empty, List.foldl_cons, List.foldl_append,
    foldl_pushUniqueOpt_map_stepOp RuntimeOp.closureTarget? stepOp_closureTarget]
  cbv

/-- For any reference-count schedule, the filtered pair module's closure capture
descriptor table is unconditionally `#[#[.tobject]]`. -/
theorem pairModule_closureDescriptors (q : PairProgram.Invocation) :
    (pairModule q).closureDescriptors = #[#[.tobject]] := by
  simp only [pairModule, collectClosureDescriptors_eq]
  rw [collectRuntimeOps_pairModule_eq,
    foldl_pushUniqueOpt_collectRuntimeList RuntimeOp.closureDescriptor?
      beq_self_eq_true _ collectorAligned_empty]
  simp only [Array.foldl_empty, List.foldl_cons, List.foldl_append,
    foldl_pushUniqueOpt_map_stepOp RuntimeOp.closureDescriptor? stepOp_closureDescriptor]
  cbv

/-- Index `0` in `(pairModule q).closureDispatch` resolves to `` `project ``. -/
theorem pairModule_closureDispatch_lookup_zero (q : PairProgram.Invocation) :
    ClosureDispatchTable.lookup? (pairModule q).closureDispatch 0 = some `project := by
  rw [pairModule_closureDispatch]
  rfl

/-- The target identifier of `` `project `` in `(pairModule q).closureDispatch` is `0`. -/
theorem pairModule_closureTargetId_project (q : PairProgram.Invocation) :
    closureTargetId (pairModule q).closureDispatch `project = .ok 0 := by
  rw [pairModule_closureDispatch]
  cbv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
