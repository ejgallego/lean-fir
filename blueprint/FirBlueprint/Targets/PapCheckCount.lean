import FirBlueprint.Targets.PapCheckNumeric
import FirBlueprint.Targets.PapCheckIndices
import FirBlueprint.Targets.PapScanImports
import FirBlueprint.Targets.PairScheduleCountNumeric

/-! Numeric adaptation of count updates in the shortened caller. Each occurrence
keeps its own call instruction, including repeated uses of the same host. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- If every scheduled count operation in `steps` has a numeric runtime
`FirTalos.callIndex?` in `sym`, then adapting `countCode steps` under
`pairRow q.steps` and `[]` labels succeeds with exact tape
`ids.flatMap fun id => [.localGet 2, .call id]`, paired pointwise via
`List.Forall₂`. -/
theorem pairRow_countCode_adapt_of_callIndices
    (q : PairProgram.Invocation) {sym : Fir.Wasm.Module} (steps : List (Bool × Nat))
    (hIndices :
      ∀ step ∈ steps,
        ∃ id,
          FirTalos.callIndex? sym
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id) :
    ∃ ids : List Nat,
      List.Forall₂
        (fun step id =>
          FirTalos.callIndex? sym
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id)
        steps ids ∧
      FirTalos.instructions sym (pairRow q.steps) [] (countCode steps) =
        .ok (ids.flatMap fun id => [Wasm.Instruction.localGet 2, .call id]) := by
  rw [instructions_pairRow_eq_entryRow]
  exact q.countCode_adapt_of_callIndices steps hIndices

/-- Unconditional numeric adaptation of `countCode q.steps` in `pairModule q`
under `pairRow q.steps` and `[]` labels. -/
theorem pairModule_countCode_adapt (q : PairProgram.Invocation) :
    ∃ ids : List Nat,
      List.Forall₂
        (fun step id =>
          FirTalos.callIndex? (pairModule q)
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id)
        q.steps ids ∧
      FirTalos.instructions (pairModule q) (pairRow q.steps) [] (countCode q.steps) =
        .ok (ids.flatMap fun id => [Wasm.Instruction.localGet 2, .call id]) := by
  refine pairRow_countCode_adapt_of_callIndices q q.steps fun step hMem => ?_
  obtain ⟨index, _, _, found, _⟩ := pairModule_runtimeOp_callIndex q
    ((mem_pairModule_runtimeOperations_iff q _).mpr (.inr ⟨step, hMem, rfl⟩))
  exact ⟨index, found⟩

/-- Adapting `countCode steps` under `pairRow q.steps` and `[]` labels succeeds
in `sym` if and only if every scheduled operation in `steps` has a numeric
`FirTalos.callIndex?` in `sym`. -/
theorem pairRow_countCode_adapt_iff_callIndices
    (q : PairProgram.Invocation) {sym : Fir.Wasm.Module} (steps : List (Bool × Nat)) :
    (∃ tape, FirTalos.instructions sym (pairRow q.steps) [] (countCode steps) = .ok tape) ↔
      ∀ step ∈ steps,
        ∃ id,
          FirTalos.callIndex? sym
            (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) =
            some id := by
  rw [instructions_pairRow_eq_entryRow]
  exact q.countCode_adapt_iff_callIndices steps

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
