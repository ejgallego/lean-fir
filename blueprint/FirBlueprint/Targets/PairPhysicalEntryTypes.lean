import FirBlueprint.Targets.PairPhysicalInterface
import FirBlueprint.Targets.PairPhysicalRuntime
import FirBlueprint.Targets.PairPhysicalCountTypes
import FirBlueprint.Targets.PairPhysicalCaptureTypes
import FirBlueprint.Targets.PairPhysicalPartialTypes
import FirBlueprint.Targets.PairPhysicalSaturatedTypes
import FirBlueprint.Targets.PairPhysicalMatchTypes
import FirBlueprint.Targets.PairCountSignatures
import FirBlueprint.Targets.PairNumericCheck
import Batteries.Tactic.OpenPrivate

open Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem initialized_clean (init : List Nat) :
    let s := ({stack := [], initialized := init} : CheckState).initialize 3
    s.stack = [] ∧ s.transfers = [] := by
  simp only [CheckState.initialize]
  split <;> exact ⟨rfl, rfl⟩

/-- A two-test candidate checks like an empty prefix. Both branches
write a result local or transfer to a further candidate. -/
theorem physical_branch_types {m : Wasm.Module}
    {a b d e j : Nat} {labels : List LabelType} {init : List Nat} {miss : Program}
    (ha : m.funcSig? a = some {params := [.i32], results := [.i32]})
    (hb : m.funcSig? b = some {params := [.i32], results := [.i32]})
    (hd : m.funcSig? d = some {params := [.i32], results := [.i32]})
    (he : m.funcSig? e = some {params := [.i32], results := [.i32]})
    (hj : m.funcSig? j = some {params := [.i32, .i32], results := [.i32]})
    {n : CheckState}
    (fallback : Program.checkTypes m [.i32,.i32,.i32,.i32] [.i32]
      ((0,some []) :: (0,some []) :: labels) miss {stack := [], initialized := init} =
      .ok (some n))
    (empty : n.stack = []) (clean : n.transfers = []) (tail : Program) :
    Program.checkTypes m [.i32,.i32,.i32,.i32] [.i32] labels
      (dispatchBranchTape a b d e j miss ++ tail) {stack := [], initialized := init} =
    Program.checkTypes m [.i32,.i32,.i32,.i32] [.i32] labels tail
      {stack := [], initialized := init} := by
  obtain ⟨stk, tr⟩ := initialized_clean init
  have saturated := physical_saturated_types he hj ((0,some []) :: (0,some []) :: labels) init
  have second := physical_match_types (rest := []) (labels := (0, some []) :: labels) hd saturated fallback stk tr empty clean
  rw [List.append_nil, Program.checkTypes.eq_def (program := [])] at second
  exact physical_match_types ha (physical_partial_types hb _ init) second stk tr rfl rfl

/-- Full type checking ends in the return transfer. In particular Talos
never takes the early exit for an unhandled instruction. -/
theorem physical_entry_types (q : Invocation) (i : ScheduleIndices q) :
    Program.checkTypes (q.physicalModule i.body) [.i32,.i32,.i32,.i32] [.i32]
      [(1,some [.i32])] i.body {stack := [], initialized := [0,1]} =
      .ok (some {stack := [], initialized := [3,2,0,1], unreachable := true, transfers := [0]}) := by
  let m := q.physicalModule i.body
  let labels : List LabelType := [(1,some [.i32])]
  let nested : List LabelType := (0, some []) :: (0, some []) :: labels
  let init := [2,0,1]
  have mm := physical_branch_types (labels := nested) (init := init)
    (q.physical_runtime_sig i.body i.hMainMatch0)
    (q.physical_runtime_sig i.body i.hMainPartial)
    (q.physical_runtime_sig i.body i.hMainMatch1)
    (q.physical_runtime_sig i.body i.hMainField) (q.physical_main_sig i.body)
    (physical_unreachable_types m _ init) rfl rfl []
  rw [List.append_nil, Program.checkTypes.eq_def (program := [])] at mm
  have dispatch := physical_branch_types (labels := labels) (init := init)
    (q.physical_runtime_sig i.body i.hProjMatch0)
    (q.physical_runtime_sig i.body i.hProjPartial)
    (q.physical_runtime_sig i.body i.hProjMatch1)
    (q.physical_runtime_sig i.body i.hProjField) (q.physical_project_sig i.body) mm
    rfl rfl [.localGet 3, .localSet 3, .localGet 3, .ret]
  have counts : ∀ j ∈ i.counts, m.funcSig? j = some {params := [.i32], results := []} :=
    (q.physical_step_sigs i (m := m) (fun _ _ h => q.physical_runtime_sig i.body h)).1
  change Program.checkTypes m _ _ labels
    ([_ , _, _] ++ (i.counts.flatMap _) ++ dispatchTape _ _ _ _ _ _ _ _ _ ++
      [.localSet 3,.localGet 3,.ret]) _ = _
  rw [List.append_assoc, List.append_assoc,
    physical_capture_types (q.physical_runtime_sig i.body i.hProjPartial),
    physical_count_types counts, dispatchTape, List.append_assoc]
  exact dispatch.trans (physical_return_tail_types m labels)
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
