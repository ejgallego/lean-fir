import FirBlueprint.Targets.PapResumeConcrete
import FirBlueprint.Targets.PapResumeFiltered

/-! Exact compiler equations for `compileClosureDispatch` and `compileLetValue`
on `resumeFilteredProgram first steps extras` and `PairProgram.applyPair`.

Unfiltered (`closureCandidates? = none`) and filtered (`closureCandidates? = some ...`)
contexts reduce directly to `compileClosureCandidateChain` over the exact row
decompositions proved in `PapResumeConcrete` and `PapResumeFiltered`, followed
by `[.localGet r]`, without duplicating any compiler definition. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram

private theorem getLocal_of_findLocalKind?
    (ctx : Fir.Wasm.Context) (fvarId : FVarId) (kind : AbiKind)
    (hFind : findLocalKind? ctx.localKinds fvarId = some kind) :
    getLocal ctx fvarId = .ok (.localGet fvarId, kind) := by
  unfold getLocal
  rw [hFind]

private theorem compileArgs_singleton_fvar
    (ctx : Fir.Wasm.Context) (fvarId : FVarId) (kind : AbiKind)
    (hFind : findLocalKind? ctx.localKinds fvarId = some kind) :
    compileArgs ctx #[.fvar fvarId] = .ok ([.localGet fvarId], #[kind]) := by
  unfold compileArgs
  rw [← Array.foldlM_toList]
  have hArg : compileArg ctx (.fvar fvarId) = .ok ([.localGet fvarId], kind) := by
    simp only [compileArg, hFind]
  simp only [List.foldlM_cons, List.foldlM_nil, hArg,
    Bind.bind, Except.bind, pure, Except.pure, List.nil_append]
  rfl

/-- Unfiltered closure dispatch on `resumeFilteredProgram first steps extras`
(`ctx.closureCandidates? = none`) compiles to `compileClosureCandidateChain`
over `entryFirstPrefix extras ++ [pairCandidateRowFixed1 `project]` followed by
the result load `[.localGet r]`. -/
theorem compileClosureDispatch_resumeFilteredProgram_unfiltered
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNe : ∀ e ∈ extras, e.1 ≠ `project)
    (ctx : Fir.Wasm.Context)
    (hProgram : ctx.program = resumeFilteredProgram first steps extras)
    (hCandidates : ctx.closureCandidates? = none) :
    compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject] =
      compileClosureCandidateChain
        (entryFirstPrefix extras ++ [pairCandidateRowFixed1 `project]) ++ [.localGet r] := by
  rw [compileClosureDispatch_eq_chain, hCandidates, hProgram]
  dsimp only [Option.getD]
  rw [(resumeFilteredProgram_unfiltered_prefix extras first steps hNe).1]

/-- Closure dispatch on `resumeFilteredProgram first steps extras` filtered by
the singleton project name filter (`#[`project]`) compiles to
`compileClosureCandidateChain` over
`projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]` followed by
`[.localGet r]`. -/
theorem compileClosureDispatch_resumeFilteredProgram_projectFilter
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNe : ∀ e ∈ extras, e.1 ≠ `project)
    (ctx : Fir.Wasm.Context)
    (hProgram : ctx.program = resumeFilteredProgram first steps extras)
    (hCandidates :
      ctx.closureCandidates? =
        some ((resumeFilteredProgram first steps extras).decls.filter
          fun d => #[`project].contains d.name)) :
    compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject] =
      compileClosureCandidateChain
        (projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]) ++ [.localGet r] := by
  rw [compileClosureDispatch_eq_chain, hCandidates, hProgram]
  dsimp only [Option.getD]
  rw [(resumeFilteredProgram_filtered_savings extras first steps hNe).1]

/-- Closure dispatch on `resumeFilteredProgram first steps extras` with the
scanned candidate array `candidates (resumeFilteredProgram first steps extras)`
compiles to `compileClosureCandidateChain` over
`projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]` followed by
`[.localGet r]`. -/
theorem compileClosureDispatch_resumeFilteredProgram_filtered
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNe : ∀ e ∈ extras, e.1 ≠ `project)
    (ctx : Fir.Wasm.Context)
    (hProgram : ctx.program = resumeFilteredProgram first steps extras)
    (hCandidates :
      ctx.closureCandidates? = some (candidates (resumeFilteredProgram first steps extras))) :
    compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject] =
      compileClosureCandidateChain
        (projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]) ++ [.localGet r] := by
  apply compileClosureDispatch_resumeFilteredProgram_projectFilter first steps extras hNe ctx hProgram
  rw [hCandidates]
  unfold candidates
  rw [targets_resumeFilteredProgram]

/-- For any compiler context whose `localKinds` binds `c` to some ABI kind and
`p` to `.tobject`, `compileLetValue` on `PairProgram.applyPair` reduces exactly
to `compileClosureDispatch`. -/
theorem compileLetValue_applyPair_eq_compileClosureDispatch
    (ctx : Fir.Wasm.Context) {closureKind : AbiKind}
    (hC : findLocalKind? ctx.localKinds c = some closureKind)
    (hP : findLocalKind? ctx.localKinds p = some .tobject) :
    compileLetValue ctx PairProgram.applyPair =
      .ok (compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject]) :=
  compileLetValue_fvar_dispatch ctx r c ty #[.fvar p] .tobject closureKind
    [.localGet p] #[.tobject] rfl
    (getLocal_of_findLocalKind? ctx c closureKind hC)
    (compileArgs_singleton_fvar ctx p .tobject hP)
    rfl

/-- Unfiltered `compileLetValue` for `PairProgram.applyPair` on
`resumeFilteredProgram first steps extras` compiles to
`compileClosureCandidateChain` over
`entryFirstPrefix extras ++ [pairCandidateRowFixed1 `project]` followed by
`[.localGet r]`. -/
theorem compileLetValue_applyPair_resumeFilteredProgram_unfiltered
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNe : ∀ e ∈ extras, e.1 ≠ `project)
    (ctx : Fir.Wasm.Context) {closureKind : AbiKind}
    (hProgram : ctx.program = resumeFilteredProgram first steps extras)
    (hCandidates : ctx.closureCandidates? = none)
    (hC : findLocalKind? ctx.localKinds c = some closureKind)
    (hP : findLocalKind? ctx.localKinds p = some .tobject) :
    compileLetValue ctx PairProgram.applyPair =
      .ok (compileClosureCandidateChain
        (entryFirstPrefix extras ++ [pairCandidateRowFixed1 `project]) ++ [.localGet r]) := by
  rw [compileLetValue_applyPair_eq_compileClosureDispatch ctx hC hP,
    compileClosureDispatch_resumeFilteredProgram_unfiltered
      first steps extras hNe ctx hProgram hCandidates]

/-- Scanned-candidate `compileLetValue` for `PairProgram.applyPair` on
`resumeFilteredProgram first steps extras` compiles to
`compileClosureCandidateChain` over
`projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]` followed by
`[.localGet r]`. -/
theorem compileLetValue_applyPair_resumeFilteredProgram_filtered
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNe : ∀ e ∈ extras, e.1 ≠ `project)
    (ctx : Fir.Wasm.Context) {closureKind : AbiKind}
    (hProgram : ctx.program = resumeFilteredProgram first steps extras)
    (hCandidates :
      ctx.closureCandidates? = some (candidates (resumeFilteredProgram first steps extras)))
    (hC : findLocalKind? ctx.localKinds c = some closureKind)
    (hP : findLocalKind? ctx.localKinds p = some .tobject) :
    compileLetValue ctx PairProgram.applyPair =
      .ok (compileClosureCandidateChain
        (projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]) ++ [.localGet r]) := by
  rw [compileLetValue_applyPair_eq_compileClosureDispatch ctx hC hP,
    compileClosureDispatch_resumeFilteredProgram_filtered
      first steps extras hNe ctx hProgram hCandidates]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
