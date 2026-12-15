import FirBlueprint.Targets.ObjectBoundaryReached
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)


private theorem read_slot {m : Wasm.Module} {env : Wasm.HostEnv Host} {st : Wasm.Store Host}
    {l : Wasm.Locals} {index f : Nat} {rest : Wasm.Program} {v : Wasm.Value}
    (read : l.get index = some v) :
    Wasm.exec (f+1) m st l (.localGet index :: rest) env =
      Wasm.exec (f+1) m st { l with values := v :: l.values } rest env := by
  simp only [Wasm.exec, Wasm.execOne.eq_def, read]

private theorem write_slot {m : Wasm.Module} {env : Wasm.HostEnv Host} {st : Wasm.Store Host}
    {l updated : Wasm.Locals} {index f : Nat} {rest : Wasm.Program} {v : Wasm.Value}
    (stack : l.values = [v]) (write : l.set? index v = some updated) :
    Wasm.exec (f+1) m st l (.localSet index :: rest) env =
      Wasm.exec (f+1) m st { updated with values := [] } rest env := by
  simp only [Wasm.exec, Wasm.execOne.eq_def, stack, write]

private theorem saturated_arm
    {m : Wasm.Module} {env : Wasm.HostEnv Host} {st final : Wasm.Store Host}
    {field fn : Nat} {a b addr x : Wasm.Value} (f : Nat)
    (project : Wasm.run (f+1) m field st [addr] env = .Success [x] final)
    (returned : Wasm.run (f+1) m fn final [b,x] env = .Success [b] final) :
    Wasm.exec (f+2) m st ⟨[a,b], [addr, .i32 0], []⟩
      [.localGet 2, .call field, .localGet 1, .call fn, .localSet 3] env =
      .Fallthrough final ⟨[a,b], [addr, b], []⟩ := by
  rw [read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [project]
  rw [read_slot (v := b) rfl, Wasm.exec_call_cons]
  simp only [returned]
  rw [write_slot (v := b) (updated := ⟨[a,b], [addr,b], [b]⟩) rfl rfl]
  simp only [Wasm.exec]

private theorem chosen_branch
    {m : Wasm.Module} {env : Wasm.HostEnv Host} {st next final : Wasm.Store Host}
    {hit field fn : Nat} {a b addr x : Wasm.Value} (f : Nat) (unused : Wasm.Program)
    (matchesOne : Wasm.run (f+2) m hit st [addr] env = .Success [.i32 1] next)
    (project : Wasm.run (f+1) m field next [addr] env = .Success [x] final)
    (returned : Wasm.run (f+1) m fn final [b,x] env = .Success [b] final) :
    Wasm.exec (f+3) m st ⟨[a,b], [addr, .i32 0], []⟩
      [.localGet 2, .call hit,
       .iff 0 0 [.localGet 2, .call field, .localGet 1, .call fn, .localSet 3] unused] env =
      .Fallthrough final ⟨[a,b], [addr, b], []⟩ := by
  rw [read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [matchesOne]
  rw [Wasm.exec_iff_cons (c := 1) (vs := []) rfl, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [saturated_arm (a := a) f project returned, Wasm.exec, List.take_zero, List.drop_zero, List.nil_append]

/-- A miss at zero captures and a hit at one capture select the saturated
projection. The underapplication slot and all later alternatives can vary.
The final two assignments keep the second input on top. -/
theorem dispatch_run
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {start live tested next final : Wasm.Store Host}
    {miss hit field fn : Nat} {a b addr x : Wasm.Value} (f partialIdx : Nat)
    (unused : Wasm.Program)
    (allocated : Wasm.run (f+3) m 0 start [a] env = .Success [addr] live)
    (matchesZero : Wasm.run (f+3) m miss live [addr] env = .Success [.i32 0] tested)
    (matchesOne : Wasm.run (f+2) m hit tested [addr] env = .Success [.i32 1] next)
    (project : Wasm.run (f+1) m field next [addr] env = .Success [x] final)
    (returned : Wasm.run (f+1) m fn final [b,x] env = .Success [b] final) :
    Wasm.exec (f+4) m start ⟨[a,b], [.i32 0, .i32 0], []⟩
      ([.localGet 0, .call 0, .localSet 2] ++
        Invocation.dispatchBranchTape miss partialIdx hit field fn unused ++
        [.localGet 3, .localSet 3, .localGet 3, .ret]) env =
      .Return final [b] := by
  simp only [Invocation.dispatchBranchTape, List.cons_append, List.nil_append]
  rw [read_slot (v := a) rfl, Wasm.exec_call_cons]
  simp only [allocated]
  rw [write_slot (v := addr) (updated := ⟨[a,b], [addr,.i32 0], [addr]⟩) rfl rfl,
    read_slot (v := addr) rfl, Wasm.exec_call_cons]
  simp only [matchesZero]
  rw [Wasm.exec_iff_cons (c := 0) (vs := []) rfl, ite_eq_right (by simp : ¬(0 : UInt32) ≠ 0)]
  simp only [chosen_branch (a := a) f unused matchesOne project returned]
  rw [read_slot (v := b) rfl, write_slot (v := b) (updated := ⟨[a,b], [addr,b], [b]⟩) rfl rfl,
    read_slot (v := b) rfl]
  simp only [Wasm.exec, Wasm.execOne.eq_def]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
