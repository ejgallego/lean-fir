import FirBlueprint.Targets.PairScheduleHostIndices
import FirBlueprint.Targets.PairRuntimeMembers
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairCallIndex
import FirTalos.ConcreteRuntimeAlignment

/-! Direct numeric instruction adaptation of `PairProgram.dispatch` in
`q.symbolicModule` for arbitrary reference-count schedules, without assuming
whole-module adaptation or physical validation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Exact numeric Wasm shape of one two-arm closure-dispatch candidate block
(`branches`) in `entryRow q.steps`. -/
def dispatchBranchTape (match0 partialIdx match1 fieldIdx declIdx : Nat)
    (rest : Wasm.Program) : Wasm.Program :=
  [.localGet 2, .call match0,
   .iff 0 0 [.localGet 1, .call partialIdx, .localSet 3]
     [.localGet 2, .call match1,
      .iff 0 0 [.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3] rest]]

/-- Exact numeric Wasm shape of `PairProgram.dispatch` in `q.symbolicModule`,
parameterized by the eight runtime import indices and the import count (which
fixes the internal declaration call indices for `` `project `` and `` `main ``). -/
def dispatchTape
    (projMatch0 projPartial projMatch1 projField
     mainMatch0 mainPartial mainMatch1 mainField importCount : Nat) : Wasm.Program :=
  dispatchBranchTape projMatch0 projPartial projMatch1 projField importCount
    (dispatchBranchTape mainMatch0 mainPartial mainMatch1 mainField (importCount + 1)
      [.unreachable]) ++ [.localGet 3]

private theorem findFVar?_entryRow_p (steps0 : List (Bool × Nat)) :
    FirTalos.findFVar? ((entryRow steps0).params.toList ++ (entryRow steps0).locals.toList) p =
      some 1 := by
  simp [entryRow, FirTalos.findFVar?, u, p]

private theorem findFVar?_entryRow_c (steps0 : List (Bool × Nat)) :
    FirTalos.findFVar? ((entryRow steps0).params.toList ++ (entryRow steps0).locals.toList) c =
      some 2 := by
  simp [entryRow, FirTalos.findFVar?, u, p, c]

private theorem findFVar?_entryRow_r (steps0 : List (Bool × Nat)) :
    FirTalos.findFVar? ((entryRow steps0).params.toList ++ (entryRow steps0).locals.toList) r =
      some 3 := by
  simp [entryRow, FirTalos.findFVar?, u, p, c, r]

private theorem instructions_branches_of_callIndices
    {sym : Fir.Wasm.Module} {steps0 : List (Bool × Nat)} {labels : LabelContext}
    {name : Name} {rest : List Fir.Wasm.Instruction} {restTape : Wasm.Program}
    {match0 partialIdx match1 fieldIdx declIdx : Nat}
    (hMatch0 : FirTalos.callIndex? sym (.runtime (.closureMatches name 2 0)) = some match0)
    (hPartial : FirTalos.callIndex? sym (.runtime (partialOp name)) = some partialIdx)
    (hMatch1 : FirTalos.callIndex? sym (.runtime (.closureMatches name 2 1)) = some match1)
    (hField : FirTalos.callIndex? sym (.runtime (fieldOp name)) = some fieldIdx)
    (hDecl : FirTalos.callIndex? sym (.declaration name) = some declIdx)
    (hRest : FirTalos.instructions sym (entryRow steps0) (none :: none :: labels) rest =
      .ok restTape) :
    FirTalos.instructions sym (entryRow steps0) labels (branches name rest) =
      .ok (dispatchBranchTape match0 partialIdx match1 fieldIdx declIdx restTape) := by
  have hGetP : ∀ ls : LabelContext,
      FirTalos.instruction sym (entryRow steps0) ls (.localGet p) = .ok (.localGet 1) :=
    fun _ => instruction_localGet (findFVar?_entryRow_p steps0)
  have hGetC : ∀ ls : LabelContext,
      FirTalos.instruction sym (entryRow steps0) ls (.localGet c) = .ok (.localGet 2) :=
    fun _ => instruction_localGet (findFVar?_entryRow_c steps0)
  have hSetR : ∀ ls : LabelContext,
      FirTalos.instruction sym (entryRow steps0) ls (.localSet r) = .ok (.localSet 3) :=
    fun _ => instruction_localSet (findFVar?_entryRow_r steps0)
  have hInnerThen :
      FirTalos.instructions sym (entryRow steps0) (none :: none :: labels)
        [.localGet c, .call (.runtime (fieldOp name)), .localGet p,
         .call (.declaration name), .localSet r] =
        .ok [.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3] := by
    simp only [FirTalos.instructions, hGetC, hGetP, hSetR,
      instruction_call hField, instruction_call hDecl,
      Bind.bind, Except.bind, pure, Except.pure]
  have hInnerIf :
      FirTalos.instruction sym (entryRow steps0) (none :: labels)
        (.ifElse [.localGet c, .call (.runtime (fieldOp name)), .localGet p,
                  .call (.declaration name), .localSet r] rest) =
        .ok (.iff 0 0 [.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3]
              restTape) :=
    instruction_ifElse hInnerThen hRest
  have hOuterThen :
      FirTalos.instructions sym (entryRow steps0) (none :: labels)
        [.localGet p, .call (.runtime (partialOp name)), .localSet r] =
        .ok [.localGet 1, .call partialIdx, .localSet 3] := by
    simp only [FirTalos.instructions, hGetP, hSetR, instruction_call hPartial,
      Bind.bind, Except.bind, pure, Except.pure]
  have hOuterElse :
      FirTalos.instructions sym (entryRow steps0) (none :: labels)
        [.localGet c, .call (.runtime (.closureMatches name 2 1)),
         .ifElse [.localGet c, .call (.runtime (fieldOp name)), .localGet p,
                  .call (.declaration name), .localSet r] rest] =
        .ok [.localGet 2, .call match1,
             .iff 0 0 [.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3]
               restTape] := by
    simp only [FirTalos.instructions, hGetC, instruction_call hMatch1, hInnerIf,
      Bind.bind, Except.bind, pure, Except.pure]
  have hOuterIf :
      FirTalos.instruction sym (entryRow steps0) labels
        (.ifElse [.localGet p, .call (.runtime (partialOp name)), .localSet r]
          [.localGet c, .call (.runtime (.closureMatches name 2 1)),
           .ifElse [.localGet c, .call (.runtime (fieldOp name)), .localGet p,
                    .call (.declaration name), .localSet r] rest]) =
        .ok (.iff 0 0 [.localGet 1, .call partialIdx, .localSet 3]
              [.localGet 2, .call match1,
               .iff 0 0 [.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3]
                 restTape]) :=
    instruction_ifElse hOuterThen hOuterElse
  simp only [branches, dispatchBranchTape, FirTalos.instructions, hGetC,
    instruction_call hMatch0, hOuterIf, Bind.bind, Except.bind, pure, Except.pure]

private theorem callIndex?_runtime_of_mem
    (q : Invocation) {op : RuntimeOp}
    (hMem : op ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps]) :
    ∃ idx, FirTalos.callIndex? q.symbolicModule (.runtime op) = some idx := by
  obtain ⟨id, _, _, found, _⟩ := q.runtimeOp_callIndex hMem
  exact ⟨id, found⟩

private theorem dispatch_ops_mem_symbolicModule (q : Invocation) :
    .closureMatches `project 2 0 ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] ∧
      partialOp `project ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] ∧
      .closureMatches `project 2 1 ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] ∧
      fieldOp `project ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] ∧
      .closureMatches `main 2 0 ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] ∧
      partialOp `main ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] ∧
      .closureMatches `main 2 1 ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] ∧
      fieldOp `main ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] := by
  simp only [q.mem_collectRuntimeOps_iff]
  refine ⟨.inl ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_⟩ <;>
    simp [operations, partialOp, fieldOp]

variable (q : Invocation)

/-- Given the eight runtime import indices for the dispatch operations in
`q.symbolicModule`, adapting `PairProgram.dispatch` succeeds and produces the
exact nested Wasm `dispatchTape` with declaration call indices
`q.symbolicModule.imports.size` (`` `project ``) and
`q.symbolicModule.imports.size + 1` (`` `main ``). -/
theorem instructions_dispatch_of_callIndices
    {projMatch0 projPartial projMatch1 projField
     mainMatch0 mainPartial mainMatch1 mainField : Nat}
    (hProjMatch0 :
      FirTalos.callIndex? q.symbolicModule (.runtime (.closureMatches `project 2 0)) =
        some projMatch0)
    (hProjPartial :
      FirTalos.callIndex? q.symbolicModule (.runtime (partialOp `project)) = some projPartial)
    (hProjMatch1 :
      FirTalos.callIndex? q.symbolicModule (.runtime (.closureMatches `project 2 1)) =
        some projMatch1)
    (hProjField :
      FirTalos.callIndex? q.symbolicModule (.runtime (fieldOp `project)) = some projField)
    (hMainMatch0 :
      FirTalos.callIndex? q.symbolicModule (.runtime (.closureMatches `main 2 0)) = some mainMatch0)
    (hMainPartial :
      FirTalos.callIndex? q.symbolicModule (.runtime (partialOp `main)) = some mainPartial)
    (hMainMatch1 :
      FirTalos.callIndex? q.symbolicModule (.runtime (.closureMatches `main 2 1)) = some mainMatch1)
    (hMainField :
      FirTalos.callIndex? q.symbolicModule (.runtime (fieldOp `main)) = some mainField) :
    FirTalos.instructions q.symbolicModule (entryRow q.steps) [] dispatch =
      .ok (dispatchTape projMatch0 projPartial projMatch1 projField
             mainMatch0 mainPartial mainMatch1 mainField q.symbolicModule.imports.size) := by
  have hProjDecl :
      FirTalos.callIndex? q.symbolicModule (.declaration `project) =
        some q.symbolicModule.imports.size :=
    q.callIndex_project_symbolicModule
  have hMainDecl :
      FirTalos.callIndex? q.symbolicModule (.declaration `main) =
        some (q.symbolicModule.imports.size + 1) :=
    q.callIndex_main_symbolicModule
  have hUnreach :
      FirTalos.instructions q.symbolicModule (entryRow q.steps) [none, none, none, none]
        [.unreachable] = .ok [.unreachable] := by
    simp [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  have hMainBranches :=
    instructions_branches_of_callIndices hMainMatch0 hMainPartial hMainMatch1 hMainField
      hMainDecl hUnreach
  have hProjBranches :=
    instructions_branches_of_callIndices hProjMatch0 hProjPartial hProjMatch1 hProjField
      hProjDecl hMainBranches
  have hGetR :
      FirTalos.instructions q.symbolicModule (entryRow q.steps) [] [.localGet r] =
        .ok [.localGet 3] := by
    simp [FirTalos.instructions, instruction_localGet (findFVar?_entryRow_r q.steps),
      Bind.bind, Except.bind, pure, Except.pure]
  exact instructions_append_of_success hProjBranches hGetR

/-- Unconditional numeric adaptation of `PairProgram.dispatch` in
`q.symbolicModule` for arbitrary `Invocation q`: all eight runtime branch
indices resolve in `q.symbolicModule`, the declaration calls resolve to
`q.symbolicModule.imports.size` and `q.symbolicModule.imports.size + 1`, and
`FirTalos.instructions` yields the exact `dispatchTape`. -/
theorem instructions_dispatch_symbolicModule :
    ∃ projMatch0 projPartial projMatch1 projField
      mainMatch0 mainPartial mainMatch1 mainField,
      FirTalos.callIndex? q.symbolicModule (.runtime (.closureMatches `project 2 0)) =
        some projMatch0 ∧
      FirTalos.callIndex? q.symbolicModule (.runtime (partialOp `project)) = some projPartial ∧
      FirTalos.callIndex? q.symbolicModule (.runtime (.closureMatches `project 2 1)) =
        some projMatch1 ∧
      FirTalos.callIndex? q.symbolicModule (.runtime (fieldOp `project)) = some projField ∧
      FirTalos.callIndex? q.symbolicModule (.runtime (.closureMatches `main 2 0)) =
        some mainMatch0 ∧
      FirTalos.callIndex? q.symbolicModule (.runtime (partialOp `main)) = some mainPartial ∧
      FirTalos.callIndex? q.symbolicModule (.runtime (.closureMatches `main 2 1)) =
        some mainMatch1 ∧
      FirTalos.callIndex? q.symbolicModule (.runtime (fieldOp `main)) = some mainField ∧
      FirTalos.instructions q.symbolicModule (entryRow q.steps) [] dispatch =
        .ok (dispatchTape projMatch0 projPartial projMatch1 projField
               mainMatch0 mainPartial mainMatch1 mainField q.symbolicModule.imports.size) := by
  obtain ⟨hPM0, hPP, hPM1, hPF, hMM0, hMP, hMM1, hMF⟩ := dispatch_ops_mem_symbolicModule q
  obtain ⟨projMatch0, hProjMatch0⟩ := callIndex?_runtime_of_mem q hPM0
  obtain ⟨projPartial, hProjPartial⟩ := callIndex?_runtime_of_mem q hPP
  obtain ⟨projMatch1, hProjMatch1⟩ := callIndex?_runtime_of_mem q hPM1
  obtain ⟨projField, hProjField⟩ := callIndex?_runtime_of_mem q hPF
  obtain ⟨mainMatch0, hMainMatch0⟩ := callIndex?_runtime_of_mem q hMM0
  obtain ⟨mainPartial, hMainPartial⟩ := callIndex?_runtime_of_mem q hMP
  obtain ⟨mainMatch1, hMainMatch1⟩ := callIndex?_runtime_of_mem q hMM1
  obtain ⟨mainField, hMainField⟩ := callIndex?_runtime_of_mem q hMF
  exact ⟨projMatch0, projPartial, projMatch1, projField,
    mainMatch0, mainPartial, mainMatch1, mainField,
    hProjMatch0, hProjPartial, hProjMatch1, hProjField,
    hMainMatch0, hMainPartial, hMainMatch1, hMainField,
    q.instructions_dispatch_of_callIndices
      hProjMatch0 hProjPartial hProjMatch1 hProjField
      hMainMatch0 hMainPartial hMainMatch1 hMainField⟩

/-- Existence of the numerically adapted Wasm tape for `PairProgram.dispatch` in
`q.symbolicModule` without assuming whole-module adaptation or physical
validation. -/
theorem exists_instructions_dispatch_symbolicModule :
    ∃ tape, FirTalos.instructions q.symbolicModule (entryRow q.steps) [] dispatch = .ok tape := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTape⟩ :=
    q.instructions_dispatch_symbolicModule
  exact ⟨_, hTape⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
