import FirBlueprint.Targets.ObjectPhysicalErasure
import FirBlueprint.Targets.ObjectDispatchRun
import Batteries.Tactic.OpenPrivate
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

open private read_slot write_slot from FirBlueprint.Targets.ObjectDispatchRun

private theorem exec_zero_localGet {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {st : Wasm.Store Host} {l : Wasm.Locals} {index : Nat} {rest : Wasm.Program} :
    Wasm.exec 0 m st l (.localGet index :: rest) env = .OutOfFuel := by
  simp only [Wasm.exec, Wasm.execOne.eq_def]

private theorem saturated_arm_outOfFuel
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {next final : Wasm.Store Host}
    {field fn : Nat} {a b addr x : Wasm.Value}
    (project : Wasm.run 0 m field next [addr] env = .Success [x] final)
    (calleeOutOfFuel : Wasm.run 0 m fn final [b, x] env = .OutOfFuel) :
    Wasm.exec 1 m next ⟨[a, b], [addr, .i32 0], []⟩
      [.localGet 2, .call field, .localGet 1, .call fn, .localSet 3] env =
      .OutOfFuel := by
  rw [read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [project]
  rw [read_slot (v := b) rfl, Wasm.exec_call_cons]
  simp only [calleeOutOfFuel]

private theorem enter_inner_then_outOfFuel
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {tested next : Wasm.Store Host}
    {hit field fn : Nat} {a b addr : Wasm.Value} (g : Nat) (unused : Wasm.Program)
    (matchesOne : Wasm.run g m hit tested [addr] env = .Success [.i32 1] next)
    (armOut :
      Wasm.exec g m next ⟨[a, b], [addr, .i32 0], []⟩
        [.localGet 2, .call field, .localGet 1, .call fn, .localSet 3] env =
        .OutOfFuel) :
    Wasm.exec (g + 1) m tested ⟨[a, b], [addr, .i32 0], []⟩
      [.localGet 2, .call hit,
       .iff 0 0 [.localGet 2, .call field, .localGet 1, .call fn, .localSet 3] unused] env =
      .OutOfFuel := by
  rw [read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [matchesOne]
  rw [Wasm.exec_iff_cons (c := 1) (vs := []) rfl, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [armOut]

private theorem enter_outer_else_outOfFuel
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {start live tested : Wasm.Store Host}
    {miss hit field fn : Nat} {a b addr : Wasm.Value} (f partialIdx : Nat)
    (unused : Wasm.Program)
    (allocated : Wasm.run f m 0 start [a] env = .Success [addr] live)
    (matchesZero : Wasm.run f m miss live [addr] env = .Success [.i32 0] tested)
    (branchOut :
      Wasm.exec f m tested ⟨[a, b], [addr, .i32 0], []⟩
        [.localGet 2, .call hit,
         .iff 0 0 [.localGet 2, .call field, .localGet 1, .call fn, .localSet 3] unused] env =
        .OutOfFuel) :
    Wasm.exec (f + 1) m start ⟨[a, b], [.i32 0, .i32 0], []⟩
      ([.localGet 0, .call 0, .localSet 2] ++
        Invocation.dispatchBranchTape miss partialIdx hit field fn unused ++
        [.localGet 3, .localSet 3, .localGet 3, .ret]) env =
      .OutOfFuel := by
  simp only [Invocation.dispatchBranchTape, List.cons_append, List.nil_append]
  rw [read_slot (v := a) rfl, Wasm.exec_call_cons]
  simp only [allocated]
  rw [write_slot (v := addr) (updated := ⟨[a, b], [addr, .i32 0], [addr]⟩) rfl rfl,
    read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [matchesZero]
  rw [Wasm.exec_iff_cons (c := 0) (vs := []) rfl, ite_eq_right (by simp : ¬(0 : UInt32) ≠ 0)]
  simp only [branchOut]

/-- Companion to `dispatch_run`: below fuel `4`, the generic closure-dispatch
caller runs out of fuel even when all four unary runtime imports succeed at
every fuel, provided the saturated callee runs out of fuel at fuel `0`. -/
theorem dispatch_outOfFuel
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {start live tested next final : Wasm.Store Host}
    {miss hit field fn : Nat} {a b addr x : Wasm.Value} (fuel partialIdx : Nat)
    (unused : Wasm.Program)
    (low : fuel < 4)
    (allocated : ∀ f, Wasm.run f m 0 start [a] env = .Success [addr] live)
    (matchesZero : ∀ f, Wasm.run f m miss live [addr] env = .Success [.i32 0] tested)
    (matchesOne : ∀ f, Wasm.run f m hit tested [addr] env = .Success [.i32 1] next)
    (project : ∀ f, Wasm.run f m field next [addr] env = .Success [x] final)
    (calleeOutOfFuel : Wasm.run 0 m fn final [b, x] env = .OutOfFuel) :
    Wasm.exec fuel m start ⟨[a, b], [.i32 0, .i32 0], []⟩
      ([.localGet 0, .call 0, .localSet 2] ++
        Invocation.dispatchBranchTape miss partialIdx hit field fn unused ++
        [.localGet 3, .localSet 3, .localGet 3, .ret]) env =
      .OutOfFuel := by
  match fuel with
  | 0 =>
    simp only [Invocation.dispatchBranchTape, List.cons_append, List.nil_append]
    exact exec_zero_localGet
  | 1 =>
    exact enter_outer_else_outOfFuel 0 partialIdx unused
      (allocated 0) (matchesZero 0) exec_zero_localGet
  | 2 =>
    exact enter_outer_else_outOfFuel 1 partialIdx unused
      (allocated 1) (matchesZero 1)
      (enter_inner_then_outOfFuel 0 unused (matchesOne 0) exec_zero_localGet)
  | 3 =>
    exact enter_outer_else_outOfFuel 2 partialIdx unused
      (allocated 2) (matchesZero 2)
      (enter_inner_then_outOfFuel 1 unused (matchesOne 1)
        (saturated_arm_outOfFuel (project 0) calleeOutOfFuel))
  | _ + 4 => omega


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
