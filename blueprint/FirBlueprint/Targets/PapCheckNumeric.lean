import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.PairScheduleDispatchNumeric
import Batteries.Tactic.OpenPrivate

/-! Direct numeric instruction adaptation of `PapTargets.pairDispatch` in
`pairModule q` for `pairRow q.steps` and empty label context, parameterized by
explicit `callIndex?` equations for the four `` `project `` runtime operations
and the `` `project `` declaration. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

open private findFVar?_entryRow_r instructions_branches_of_callIndices from
  FirBlueprint.Targets.PairScheduleDispatchNumeric

/-- Exact numeric Wasm shape of `PapTargets.pairDispatch`, parameterized by the
four `` `project `` runtime import indices and the `` `project `` declaration
call index. -/
def pairDispatchTape
    (projMatch0 projPartial projMatch1 projField projDecl : Nat) : Wasm.Program :=
  dispatchBranchTape projMatch0 projPartial projMatch1 projField projDecl [.unreachable] ++
    [.localGet 3]

mutual

private theorem instruction_eq_of_locals_eq
    (sym : Fir.Wasm.Module) {fn₁ fn₂ : Fir.Wasm.Function}
    (hLocals : fn₁.params.toList ++ fn₁.locals.toList = fn₂.params.toList ++ fn₂.locals.toList)
    (labels : LabelContext) (inst : Fir.Wasm.Instruction) :
    FirTalos.instruction sym fn₁ labels inst = FirTalos.instruction sym fn₂ labels inst := by
  cases inst with
  | block label body =>
      simp only [FirTalos.instruction,
        instructions_eq_of_locals_eq sym hLocals (some label :: labels) body]
  | loop label body =>
      simp only [FirTalos.instruction,
        instructions_eq_of_locals_eq sym hLocals (some label :: labels) body]
  | ifElse thenBody elseBody =>
      simp only [FirTalos.instruction,
        instructions_eq_of_locals_eq sym hLocals (none :: labels) thenBody,
        instructions_eq_of_locals_eq sym hLocals (none :: labels) elseBody]
  | _ =>
      simp [FirTalos.instruction, hLocals]
termination_by sizeOf inst

private theorem instructions_eq_of_locals_eq
    (sym : Fir.Wasm.Module) {fn₁ fn₂ : Fir.Wasm.Function}
    (hLocals : fn₁.params.toList ++ fn₁.locals.toList = fn₂.params.toList ++ fn₂.locals.toList)
    (labels : LabelContext) (body : List Fir.Wasm.Instruction) :
    FirTalos.instructions sym fn₁ labels body = FirTalos.instructions sym fn₂ labels body := by
  cases body with
  | nil => simp [FirTalos.instructions]
  | cons inst rest =>
      simp only [FirTalos.instructions,
        instruction_eq_of_locals_eq sym hLocals labels inst,
        instructions_eq_of_locals_eq sym hLocals labels rest]
termination_by sizeOf body

end

/-- Since `pairRow steps` shares the exact parameter and local layout of
`entryRow steps`, numeric instruction adaptation agrees on both functions. -/
theorem instructions_pairRow_eq_entryRow
    (sym : Fir.Wasm.Module) (steps : List (Bool × Nat))
    (labels : LabelContext) (body : List Fir.Wasm.Instruction) :
    FirTalos.instructions sym (pairRow steps) labels body =
      FirTalos.instructions sym (entryRow steps) labels body :=
  instructions_eq_of_locals_eq sym (fn₁ := pairRow steps) (fn₂ := entryRow steps) rfl labels body

/-- Given explicit `callIndex?` equations for the four `` `project `` runtime
operations and the `` `project `` declaration in `pairModule q`, adapting
`pairDispatch` in `pairRow q.steps` at empty label context succeeds and produces
`pairDispatchTape`. -/
theorem instructions_pairDispatch_of_callIndices
    (q : Invocation)
    {projMatch0 projPartial projMatch1 projField projDecl : Nat}
    (hProjMatch0 :
      FirTalos.callIndex? (pairModule q) (.runtime (.closureMatches `project 2 0)) =
        some projMatch0)
    (hProjPartial :
      FirTalos.callIndex? (pairModule q) (.runtime (partialOp `project)) = some projPartial)
    (hProjMatch1 :
      FirTalos.callIndex? (pairModule q) (.runtime (.closureMatches `project 2 1)) =
        some projMatch1)
    (hProjField :
      FirTalos.callIndex? (pairModule q) (.runtime (fieldOp `project)) = some projField)
    (hProjDecl :
      FirTalos.callIndex? (pairModule q) (.declaration `project) = some projDecl) :
    FirTalos.instructions (pairModule q) (pairRow q.steps) [] pairDispatch =
      .ok (pairDispatchTape projMatch0 projPartial projMatch1 projField projDecl) := by
  rw [instructions_pairRow_eq_entryRow]
  have hUnreach :
      FirTalos.instructions (pairModule q) (entryRow q.steps) [none, none]
        [.unreachable] = .ok [.unreachable] := by
    simp [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  have hProjBranches :=
    instructions_branches_of_callIndices hProjMatch0 hProjPartial hProjMatch1 hProjField
      hProjDecl hUnreach
  have hGetR :
      FirTalos.instructions (pairModule q) (entryRow q.steps) [] [.localGet r] =
        .ok [.localGet 3] := by
    simp [FirTalos.instructions, instruction_localGet (findFVar?_entryRow_r q.steps),
      Bind.bind, Except.bind, pure, Except.pure]
  exact instructions_append_of_success hProjBranches hGetR

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
