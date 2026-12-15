import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.PairPhysicalDepth
import Batteries.Tactic.OpenPrivate

/-! Unconditional branch-depth validation (`Wasm.Program.checkBranchDepth 0 (filteredBody q i) = .ok ()`,
and for arbitrary nesting depth) for the numerically adapted filtered caller body across
arbitrary reference-count schedules. -/

open private checkBranchDepth_nil checkBranchDepth_localGet checkBranchDepth_localSet
  checkBranchDepth_call checkBranchDepth_ret checkBranchDepth_unreachable
  checkBranchDepth_counts checkBranchDepth_dispatchBranchTape
  from FirBlueprint.Targets.PairPhysicalDepth

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem checkBranchDepth_pairDispatchTape
    (depth projMatch0 projPartial projMatch1 projField projDecl : Nat)
    (tail : Wasm.Program)
    (hTail : Wasm.Program.checkBranchDepth depth tail = .ok ()) :
    Wasm.Program.checkBranchDepth depth
      (pairDispatchTape projMatch0 projPartial projMatch1 projField projDecl ++ tail) = .ok () := by
  unfold pairDispatchTape
  rw [List.append_assoc]
  have hTail' :
      Wasm.Program.checkBranchDepth depth ([Wasm.Instruction.localGet 3] ++ tail) = .ok () :=
    checkBranchDepth_localGet depth 3 tail hTail
  have hUnreach :
      Wasm.Program.checkBranchDepth (depth + 2) [.unreachable] = .ok () :=
    checkBranchDepth_unreachable (depth + 2) [] (checkBranchDepth_nil (depth + 2))
  exact checkBranchDepth_dispatchBranchTape depth
    projMatch0 projPartial projMatch1 projField projDecl
    [.unreachable] ([Wasm.Instruction.localGet 3] ++ tail) hUnreach hTail'

/-- Physical branch-depth validation succeeds at any nesting depth for the
numerically adapted filtered caller body `filteredBody q i`. -/
theorem filteredBody_checkBranchDepth (depth : Nat) (q : Invocation) (i : ScheduleIndices q) :
    Wasm.Program.checkBranchDepth depth (filteredBody q i) = .ok () := by
  unfold filteredBody
  rw [List.append_assoc, List.append_assoc]
  have hRet :
      Wasm.Program.checkBranchDepth depth [.localSet 3, .localGet 3, .ret] = .ok () :=
    checkBranchDepth_localSet depth 3 _ <|
    checkBranchDepth_localGet depth 3 _ <|
    checkBranchDepth_ret depth _ <|
    checkBranchDepth_nil depth
  have hDispatch :=
    checkBranchDepth_pairDispatchTape depth
      i.projMatch0 i.projPartial i.projMatch1 i.projField
      (pairModule q).imports.size
      [.localSet 3, .localGet 3, .ret] hRet
  have hCounts := checkBranchDepth_counts depth i.counts _ hDispatch
  simp only [List.cons_append, List.nil_append]
  exact
    checkBranchDepth_localGet depth 0 _ <|
    checkBranchDepth_call depth i.projPartial _ <|
    checkBranchDepth_localSet depth 2 _ hCounts

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
