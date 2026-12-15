import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.ObjectDispatchRun
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open private read_slot write_slot from FirBlueprint.Targets.ObjectDispatchRun

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem dispatch_saturated_arm
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {st afterField final : Wasm.Store Host}
    {field fn : Nat} {a b addr x out : Wasm.Value} (f : Nat)
    (project : Wasm.run (f + 1) m field st [addr] env = .Success [x] afterField)
    (returned : Wasm.run (f + 1) m fn afterField [b, x] env = .Success [out] final) :
    Wasm.exec (f + 2) m st ⟨[a, b], [addr, .i32 0], []⟩
      [.localGet 2, .call field, .localGet 1, .call fn, .localSet 3] env =
      .Fallthrough final ⟨[a, b], [addr, out], []⟩ := by
  rw [read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [project]
  rw [read_slot (v := b) rfl, Wasm.exec_call_cons]
  simp only [returned]
  rw [write_slot (v := out) (updated := ⟨[a, b], [addr, out], [out]⟩) rfl rfl]
  simp only [Wasm.exec]

private theorem dispatch_chosen_branch
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {st next afterField final : Wasm.Store Host}
    {hit field fn : Nat} {a b addr x out : Wasm.Value} (f : Nat) (unused : Wasm.Program)
    (matchesOne : Wasm.run (f + 2) m hit st [addr] env = .Success [.i32 1] next)
    (project : Wasm.run (f + 1) m field next [addr] env = .Success [x] afterField)
    (returned : Wasm.run (f + 1) m fn afterField [b, x] env = .Success [out] final) :
    Wasm.exec (f + 3) m st ⟨[a, b], [addr, .i32 0], []⟩
      [.localGet 2, .call hit,
       .iff 0 0 [.localGet 2, .call field, .localGet 1, .call fn, .localSet 3] unused] env =
      .Fallthrough final ⟨[a, b], [addr, out], []⟩ := by
  rw [read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [matchesOne]
  have hOne : (1 : UInt32) ≠ 0 := by decide
  rw [Wasm.exec_iff_cons (c := 1) (vs := []) rfl]
  simp only [eq_true hOne, ↓reduceIte, dispatch_saturated_arm (a := a) f project returned,
    Wasm.exec, List.take_zero, List.drop_zero, List.nil_append]

/-- From an already allocated and updated store `live` with closure address `addr`
in local `2`, a miss at zero captures and a hit at one capture take the saturated
projection arm, thread store updates through field extraction and target
invocation, and return the target's result `out`. The underapplication slot and
all later dispatch alternatives may vary arbitrarily. -/
theorem dispatch_saturated_exec
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {live tested next afterField final : Wasm.Store Host}
    {miss hit field fn : Nat} {a b addr x out : Wasm.Value} (f partialIdx : Nat)
    (unused : Wasm.Program)
    (matchesZero : Wasm.run (f + 3) m miss live [addr] env = .Success [.i32 0] tested)
    (matchesOne : Wasm.run (f + 2) m hit tested [addr] env = .Success [.i32 1] next)
    (project : Wasm.run (f + 1) m field next [addr] env = .Success [x] afterField)
    (returned : Wasm.run (f + 1) m fn afterField [b, x] env = .Success [out] final) :
    Wasm.exec (f + 4) m live ⟨[a, b], [addr, .i32 0], []⟩
      (Invocation.dispatchBranchTape miss partialIdx hit field fn unused ++
        [.localGet 3, .localSet 3, .localGet 3, .ret]) env =
      .Return final [out] := by
  simp only [Invocation.dispatchBranchTape, List.cons_append, List.nil_append]
  rw [read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [matchesZero]
  have hZero : ¬(0 : UInt32) ≠ 0 := by decide
  rw [Wasm.exec_iff_cons (c := 0) (vs := []) rfl]
  simp only [hZero, ↓reduceIte,
    dispatch_chosen_branch (a := a) f unused matchesOne project returned]
  rw [read_slot (v := out) rfl,
    write_slot (v := out) (updated := ⟨[a, b], [addr, out], [out]⟩) rfl rfl,
    read_slot (v := out) rfl]
  simp only [Wasm.exec, Wasm.execOne.eq_def]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
