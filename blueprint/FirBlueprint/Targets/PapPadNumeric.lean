import FirBlueprint.Targets.PapCheckNumeric
import FirBlueprint.Targets.PapCheckRelocation
import Batteries.Tactic.OpenPrivate

/-! Numeric instruction adaptation of `pairDispatch` and `(pairRow q.steps).body`
for an arbitrary symbolic module `sym0` whose imports match `(pairModule q).imports`
and whose `` `project `` declaration resolves to an arbitrary index `k`, without
assuming any adapted subexpressions or whole-module validation. -/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation
open FirTalos FirTalos.Concrete FirTalos.Correctness

open private findFVar?_entryRow_r instructions_branches_of_callIndices from
  FirBlueprint.Targets.PairScheduleDispatchNumeric

private theorem callIndex?_runtime_of_imports_eq
    {sym₁ sym₂ : Fir.Wasm.Module}
    (hImports : sym₁.imports = sym₂.imports) (op : RuntimeOp) :
    FirTalos.callIndex? sym₁ (.runtime op) = FirTalos.callIndex? sym₂ (.runtime op) := by
  simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, hImports]

private theorem instructions_countCode_of_forall2
    (sym0 : Fir.Wasm.Module) (steps0 : List (Bool × Nat)) :
    ∀ {steps : List (Bool × Nat)} {ids : List Nat},
      List.Forall₂
        (fun step id =>
          FirTalos.callIndex? sym0
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
        steps ids →
      FirTalos.instructions sym0 (pairRow steps0) [] (countCode steps) =
        .ok (ids.flatMap fun id => [Wasm.Instruction.localGet 2, .call id])
  | [], [], .nil => by
      simp only [countCode, List.flatMap_nil, FirTalos.instructions, pure, Except.pure]
  | (inc, n) :: rest, id :: restIds, .cons hHead hTail => by
      have hCode :
          countCode ((inc, n) :: rest) =
            .localGet c ::
              .call (.runtime (if inc then .inc n true else .dec n true none)) ::
              countCode rest := by
        simp [countCode]
      have hc :
          FirTalos.findFVar? ((pairRow steps0).params.toList ++ (pairRow steps0).locals.toList) c =
            some 2 := rfl
      have hRest := instructions_countCode_of_forall2 sym0 steps0 hTail
      rw [hCode]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        FirTalos.instructions, FirTalos.instruction, hc, hHead, hRest,
        Bind.bind, Except.bind, pure, Except.pure]

private theorem retained_counts_of_imports
    (q : PairProgram.Invocation) (i : ScheduleIndices q)
    {sym0 : Fir.Wasm.Module} (hImports : sym0.imports = (pairModule q).imports) :
    List.Forall₂
      (fun step id =>
        FirTalos.callIndex? sym0
          (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
      q.steps i.counts := by
  refine List.Forall₂.imp ?_ (retained_counts q i)
  intro step id hCall
  exact (callIndex?_runtime_of_imports_eq hImports _).trans hCall

/-- Given explicit `callIndex?` equations for the four `` `project `` runtime
operations and the `` `project `` declaration in an arbitrary symbolic module
`sym0`, adapting `pairDispatch` in `pairRow steps` at empty label context
succeeds and produces `pairDispatchTape`. -/
theorem instructions_pairDispatch_of_callIndices_module
    (sym0 : Fir.Wasm.Module) (steps : List (Bool × Nat))
    {projMatch0 projPartial projMatch1 projField projDecl : Nat}
    (hProjMatch0 :
      FirTalos.callIndex? sym0 (.runtime (.closureMatches `project 2 0)) =
        some projMatch0)
    (hProjPartial :
      FirTalos.callIndex? sym0 (.runtime (partialOp `project)) = some projPartial)
    (hProjMatch1 :
      FirTalos.callIndex? sym0 (.runtime (.closureMatches `project 2 1)) =
        some projMatch1)
    (hProjField :
      FirTalos.callIndex? sym0 (.runtime (fieldOp `project)) = some projField)
    (hProjDecl :
      FirTalos.callIndex? sym0 (.declaration `project) = some projDecl) :
    FirTalos.instructions sym0 (pairRow steps) [] pairDispatch =
      .ok (pairDispatchTape projMatch0 projPartial projMatch1 projField projDecl) := by
  rw [instructions_pairRow_eq_entryRow]
  have hUnreach :
      FirTalos.instructions sym0 (entryRow steps) [none, none] [.unreachable] =
        .ok [.unreachable] := by
    simp [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  have hProjBranches :=
    instructions_branches_of_callIndices hProjMatch0 hProjPartial hProjMatch1 hProjField
      hProjDecl hUnreach
  have hGetR :
      FirTalos.instructions sym0 (entryRow steps) [] [.localGet r] =
        .ok [.localGet 3] := by
    simp [FirTalos.instructions, instruction_localGet (findFVar?_entryRow_r steps),
      Bind.bind, Except.bind, pure, Except.pure]
  exact instructions_append_of_success hProjBranches hGetR

/-- For any symbolic module `sym0` with `sym0.imports = (pairModule q).imports`
and `FirTalos.callIndex? sym0 (.declaration `project) = some k`, adapting
`pairDispatch` under `pairRow q.steps` yields `pairDispatchTape` using the
schedule indices `i` and declaration index `k`. -/
theorem instructions_pairDispatch_of_imports
    (q : PairProgram.Invocation) (i : ScheduleIndices q)
    (sym0 : Fir.Wasm.Module) {k : Nat}
    (hImports : sym0.imports = (pairModule q).imports)
    (hProjDecl : FirTalos.callIndex? sym0 (.declaration `project) = some k) :
    FirTalos.instructions sym0 (pairRow q.steps) [] pairDispatch =
      .ok (pairDispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField k) := by
  have keep : ∀ op ∈ [partialOp `project, .closureMatches `project 2 0,
        .closureMatches `project 2 1, fieldOp `project],
      FirTalos.callIndex? sym0 (.runtime op) =
        FirTalos.callIndex? q.symbolicModule (.runtime op) := fun op mem =>
    (callIndex?_runtime_of_imports_eq hImports op).trans
      (retained_callIndex q ((mem_pairModule_runtimeOperations_iff q op).mpr (.inl mem)))
  exact instructions_pairDispatch_of_callIndices_module sym0 q.steps
    ((keep (.closureMatches `project 2 0) (by simp)).trans i.hProjMatch0)
    ((keep (partialOp `project) (by simp)).trans i.hProjPartial)
    ((keep (.closureMatches `project 2 1) (by simp)).trans i.hProjMatch1)
    ((keep (fieldOp `project) (by simp)).trans i.hProjField)
    hProjDecl

/-- Generalization of `filtered_numeric` to an arbitrary symbolic module `sym0`
whose imports match `(pairModule q).imports` and whose `` `project ``
declaration resolves to `k`. -/
theorem filtered_numeric_of_imports
    (q : PairProgram.Invocation) (i : ScheduleIndices q)
    (sym0 : Fir.Wasm.Module) {k : Nat}
    (hImports : sym0.imports = (pairModule q).imports)
    (hProjDecl : FirTalos.callIndex? sym0 (.declaration `project) = some k) :
    FirTalos.instructions sym0 (pairRow q.steps) [] (pairRow q.steps).body =
      .ok ([.localGet 0, .call i.projPartial, .localSet 2] ++
        i.counts.flatMap (fun id => [Wasm.Instruction.localGet 2, .call id]) ++
        pairDispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField k ++
        [.localSet 3, .localGet 3, .ret]) := by
  have hPartial :
      FirTalos.callIndex? sym0 (.runtime (partialOp `project)) = some i.projPartial :=
    (callIndex?_runtime_of_imports_eq hImports (partialOp `project)).trans
      ((retained_callIndex q
        ((mem_pairModule_runtimeOperations_iff q (partialOp `project)).mpr
          (.inl (by simp)))).trans i.hProjPartial)
  have hCapture :
      FirTalos.instructions sym0 (pairRow q.steps) []
        [.localGet u, .call (.runtime (partialOp `project)), .localSet c] =
          .ok [.localGet 0, .call i.projPartial, .localSet 2] := by
    have hu :
        FirTalos.findFVar? ((pairRow q.steps).params.toList ++ (pairRow q.steps).locals.toList) u =
          some 0 := rfl
    have hc :
        FirTalos.findFVar? ((pairRow q.steps).params.toList ++ (pairRow q.steps).locals.toList) c =
          some 2 := rfl
    simp only [FirTalos.instructions, FirTalos.instruction, hu, hc, hPartial,
      Bind.bind, Except.bind, pure, Except.pure]
  have hCounts :
      FirTalos.instructions sym0 (pairRow q.steps) [] (countCode q.steps) =
        .ok (i.counts.flatMap (fun id => [Wasm.Instruction.localGet 2, .call id])) :=
    instructions_countCode_of_forall2 sym0 q.steps (retained_counts_of_imports q i hImports)
  have hDisp := instructions_pairDispatch_of_imports q i sym0 hImports hProjDecl
  have hTail :
      FirTalos.instructions sym0 (pairRow q.steps) [] [.localSet r, .localGet r, .ret] =
        .ok [.localSet 3, .localGet 3, .ret] := by
    have hr :
        FirTalos.findFVar? ((pairRow q.steps).params.toList ++ (pairRow q.steps).locals.toList) r =
          some 3 := rfl
    simp only [FirTalos.instructions, FirTalos.instruction, hr,
      Bind.bind, Except.bind, pure, Except.pure]
  change FirTalos.instructions sym0 (pairRow q.steps) []
    ([.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
      countCode q.steps ++ pairDispatch ++ [.localSet r, .localGet r, .ret]) = _
  simp only [instructions_append, hCapture, hCounts, hDisp, hTail,
    Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
