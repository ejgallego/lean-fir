import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.ObjectDispatchRun
import FirBlueprint.Targets.ObjectDispatchCutoff
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

open private
  FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.read_slot
  from FirBlueprint.Targets.ObjectDispatchRun

open private
  FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.exec_zero_localGet
  FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.saturated_arm_outOfFuel
  FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape.enter_inner_then_outOfFuel
  from FirBlueprint.Targets.ObjectDispatchCutoff

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
  (read_slot exec_zero_localGet saturated_arm_outOfFuel enter_inner_then_outOfFuel)

private theorem enter_branch_else_outOfFuel
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {live tested : Wasm.Store Host}
    {miss hit field fn : Nat} {a b addr : Wasm.Value} (f partialIdx : Nat)
    (unused : Wasm.Program)
    (matchesZero : Wasm.run f m miss live [addr] env = .Success [.i32 0] tested)
    (branchOut :
      Wasm.exec f m tested ⟨[a, b], [addr, .i32 0], []⟩
        [.localGet 2, .call hit,
         .iff 0 0 [.localGet 2, .call field, .localGet 1, .call fn, .localSet 3] unused] env =
        .OutOfFuel) :
    Wasm.exec (f + 1) m live ⟨[a, b], [addr, .i32 0], []⟩
      (Invocation.dispatchBranchTape miss partialIdx hit field fn unused ++
        [.localGet 3, .localSet 3, .localGet 3, .ret]) env =
      .OutOfFuel := by
  simp only [Invocation.dispatchBranchTape, List.cons_append, List.nil_append]
  rw [read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [matchesZero]
  have h0 : ¬((0 : UInt32) ≠ 0) := by decide
  rw [Wasm.exec_iff_cons (c := 0) (vs := []) rfl]
  simp only [h0, ↓reduceIte, branchOut]

/-- Below fuel `4`, the closure-dispatch branch tape and return suffix run out of
fuel from any post-capture state `live`, independently of the projection selector,
provided `miss`, `hit`, and `field` succeed at every fuel and the saturated callee
`fn` runs out of fuel at fuel `0`. -/
theorem dispatchBranch_outOfFuel
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {live tested next afterField : Wasm.Store Host}
    {miss hit field fn : Nat} {a b addr x : Wasm.Value} (fuel partialIdx : Nat)
    (unused : Wasm.Program)
    (low : fuel < 4)
    (matchesZero : ∀ f, Wasm.run f m miss live [addr] env = .Success [.i32 0] tested)
    (matchesOne : ∀ f, Wasm.run f m hit tested [addr] env = .Success [.i32 1] next)
    (project : ∀ f, Wasm.run f m field next [addr] env = .Success [x] afterField)
    (calleeOutOfFuel : Wasm.run 0 m fn afterField [b, x] env = .OutOfFuel) :
    Wasm.exec fuel m live ⟨[a, b], [addr, .i32 0], []⟩
      (Invocation.dispatchBranchTape miss partialIdx hit field fn unused ++
        [.localGet 3, .localSet 3, .localGet 3, .ret]) env =
      .OutOfFuel := by
  match fuel with
  | 0 =>
    simp only [Invocation.dispatchBranchTape, List.cons_append, List.nil_append]
    exact exec_zero_localGet
  | 1 =>
    exact enter_branch_else_outOfFuel 0 partialIdx unused
      (matchesZero 0) exec_zero_localGet
  | 2 =>
    exact enter_branch_else_outOfFuel 1 partialIdx unused
      (matchesZero 1)
      (enter_inner_then_outOfFuel 0 unused (matchesOne 0) exec_zero_localGet)
  | 3 =>
    exact enter_branch_else_outOfFuel 2 partialIdx unused
      (matchesZero 2)
      (enter_inner_then_outOfFuel 1 unused (matchesOne 1)
        (saturated_arm_outOfFuel (project 0) calleeOutOfFuel))
  | _ + 4 => omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
