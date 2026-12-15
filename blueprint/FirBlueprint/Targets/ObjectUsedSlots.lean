import FirBlueprint.Targets.ObjectPhysicalErasure

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

private theorem hostFn?_partialOp_project :
    hostFn? (partialOp `project) =
      some (partialApplyFn `project 2 1 #[.tobject] .tobject) := by
  simp only [partialOp, hostFn?, List.all_toArray]
  rfl

/-- Slot `0` of `s.operations` is the initial `partialOp `project` capture,
resolving to `partialApplyFn `project 2 1 #[.tobject] .tobject` with unary
signature `(1 param, 1 result)` for every shape `s`. -/
theorem partialOp_slot (s : Shape) :
    s.operations[0]? = some (partialOp `project) ∧
    hostFn? (partialOp `project) = some (partialApplyFn `project 2 1 #[.tobject] .tobject) ∧
    (partialOp `project).signature.params.size = 1 ∧
    (partialOp `project).signature.results.size = 1 := by
  rcases s with ⟨_, tb⟩
  cases tb <;> exact ⟨rfl, hostFn?_partialOp_project, rfl, rfl⟩

/-- Slot `1` of `s.operations` is `.closureMatches `project 2 0`, resolving to
`closureMatchesFn `project 2 0` with unary signature `(1 param, 1 result)` for
every shape `s`. -/
theorem closureMatchesZero_slot (s : Shape) :
    s.operations[1]? = some (.closureMatches `project 2 0) ∧
    hostFn? (.closureMatches `project 2 0) = some (closureMatchesFn `project 2 0) ∧
    (RuntimeOp.closureMatches `project 2 0).signature.params.size = 1 ∧
    (RuntimeOp.closureMatches `project 2 0).signature.results.size = 1 := by
  rcases s with ⟨_, tb⟩
  cases tb <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Slot `if s.taggedBinder then 3 else 2` of `s.operations` is
`.closureMatches `project 2 1`, resolving to `closureMatchesFn `project 2 1`
with unary signature `(1 param, 1 result)` for every shape `s`. -/
theorem closureMatchesOne_slot (s : Shape) :
    s.operations[if s.taggedBinder then 3 else 2]? = some (.closureMatches `project 2 1) ∧
    hostFn? (.closureMatches `project 2 1) = some (closureMatchesFn `project 2 1) ∧
    (RuntimeOp.closureMatches `project 2 1).signature.params.size = 1 ∧
    (RuntimeOp.closureMatches `project 2 1).signature.results.size = 1 := by
  rcases s with ⟨_, tb⟩
  cases tb <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Slot `if s.taggedBinder then 4 else 3` of `s.operations` is
`fieldOp `project`, resolving to `closureProjFn `project 2 1 0 .tobject`
with unary signature `(1 param, 1 result)` for every shape `s`. -/
theorem fieldOp_slot (s : Shape) :
    s.operations[if s.taggedBinder then 4 else 3]? = some (fieldOp `project) ∧
    hostFn? (fieldOp `project) = some (closureProjFn `project 2 1 0 .tobject) ∧
    (fieldOp `project).signature.params.size = 1 ∧
    (fieldOp `project).signature.results.size = 1 := by
  rcases s with ⟨_, tb⟩
  cases tb <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- When `s.taggedBinder = true`, the extra tagged underapplication operation
at slot `2` never aliases any of the four live dispatch slots `[0, 1, 3, 4]`
and differs from all four live runtime operations. -/
theorem tagged_extra_partialApply_distinct (s : Shape) (h : s.taggedBinder = true) :
    s.operations[2]? = some (.partialApply `project 2 1 #[.tobject] .tagged) ∧
    (2 : Nat) ∉ [0, 1, 3, 4] ∧
    RuntimeOp.partialApply `project 2 1 #[.tobject] .tagged ≠ partialOp `project ∧
    RuntimeOp.partialApply `project 2 1 #[.tobject] .tagged ≠ .closureMatches `project 2 0 ∧
    RuntimeOp.partialApply `project 2 1 #[.tobject] .tagged ≠ .closureMatches `project 2 1 ∧
    RuntimeOp.partialApply `project 2 1 #[.tobject] .tagged ≠ fieldOp `project := by
  rcases s with ⟨_, tb⟩
  dsimp only at h
  subst h
  refine ⟨rfl, by decide, ?_, ?_, ?_, ?_⟩
  · intro heq
    cases heq
  · intro heq
    cases heq
  · intro heq
    cases heq
  · intro heq
    cases heq

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
