import FirBlueprint.Targets.PapPathGap
import FirBlueprint.Targets.DispatchTargetIdentity
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Exact positive closure-matcher guard, saturated branch identification, and
selected branch uniqueness for resolved saturated closure applications. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- The resolved target emits its exact direct-call row. -/
theorem saturated_row_mem_target
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {rt : RuntimeState}
    (site : SaturatedClosureCallSite ctx decl env)
    (r : SaturatedClosureCallResolution ctx rt site) :
    ([.localGet site.closureId,
      .call (.runtime (.closureMatches r.function r.arity r.captures.size))],
     compileFixedClosureFields site.closureId r.target r.arity r.captures.size r.parameterKinds ++
       site.argumentCode ++
       [.call (.declaration r.function), .localSet decl.fvarId]) ∈
      compileClosureCandidatesForTarget ctx.program decl.fvarId site.closureId
        site.resultKind site.argumentCode site.argumentKinds r.target := by
  have hArgPos : 0 < site.argumentKinds.size :=
    Array.size_pos_iff.mpr (Array.isEmpty_eq_false_iff.mp site.argumentKinds_nonempty)
  have hSat := r.saturated
  have hFixedLt : r.captures.size < r.parameterKinds.size := by omega
  have hFixedLe : r.captures.size + site.argumentKinds.size ≤ r.parameterKinds.size := by omega
  have hArgsCompat :
      kindsLeanCompatible site.argumentKinds
        (r.parameterKinds.extract r.captures.size r.parameterKinds.size) = true :=
    kindsLeanCompatible_of_kindsRefine r.argumentsRefine
  have hResCompat : r.targetResultKind.leanCompatible site.resultKind = true :=
    AbiKind.leanCompatible_of_refines r.targetResultRefines
  have hAt :=
    saturated_matcher_eq_some decl.fvarId site.closureId site.resultKind
      site.argumentCode site.argumentKinds r.target r.parameterKinds r.captures.size
      hFixedLt r.saturated hArgsCompat r.targetResultKind r.targetResult hResCompat
  rw [r.targetName, ← r.arityEq] at hAt
  exact (mem_compileClosureCandidatesForTarget_iff ctx.program decl.fvarId site.closureId
    site.resultKind site.argumentCode site.argumentKinds r.target _).mpr
    ⟨r.parameterKinds, r.captures.size, r.parametersKnown, site.argumentKinds_nonempty,
      hFixedLt, hFixedLe, hAt⟩

private theorem target_branch_eq_saturated_of_mem
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {rt : RuntimeState}
    (site : SaturatedClosureCallSite ctx decl env)
    (r : SaturatedClosureCallResolution ctx rt site)
    {branch : List Instruction}
    (hMem :
      ([.localGet site.closureId,
        .call (.runtime (.closureMatches r.function r.arity r.captures.size))],
       branch) ∈
        compileClosureCandidatesForTarget ctx.program decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds r.target) :
    branch =
      compileFixedClosureFields site.closureId r.target r.arity r.captures.size r.parameterKinds ++
        site.argumentCode ++
        [.call (.declaration r.function), .localSet decl.fvarId] := by
  have hExpected := saturated_row_mem_target site r
  have hMem' :
      ([.localGet site.closureId,
        .call (.runtime (.closureMatches r.target.name r.parameterKinds.size r.captures.size))],
       branch) ∈
        compileClosureCandidatesForTarget ctx.program decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds r.target := by
    simpa [r.targetName, r.arityEq] using hMem
  have hExpected' :
      ([.localGet site.closureId,
        .call (.runtime (.closureMatches r.target.name r.parameterKinds.size r.captures.size))],
       compileFixedClosureFields site.closureId r.target r.arity r.captures.size r.parameterKinds ++
         site.argumentCode ++
         [.call (.declaration r.function), .localSet decl.fvarId]) ∈
        compileClosureCandidatesForTarget ctx.program decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds r.target := by
    simpa [r.targetName, r.arityEq] using hExpected
  exact (targetRow_branch_unique_of_matcher r.parametersKnown hMem' hExpected').1

/-- Under `ctx.program.NamesUnique`, the exact-branch characterization holds
for the context's selected closure-candidate table (`ctx.closureCandidates?.getD ctx.program.decls`). -/
theorem mem_selected_candidates_iff_saturated
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {rt : RuntimeState}
    (site : SaturatedClosureCallSite ctx decl env)
    (r : SaturatedClosureCallResolution ctx rt site)
    (unique : ctx.program.NamesUnique)
    (branch : List Instruction) :
    ([.localGet site.closureId,
      .call (.runtime (.closureMatches r.function r.arity r.captures.size))],
     branch) ∈
      (ctx.closureCandidates?.getD ctx.program.decls).toList.flatMap
        (compileClosureCandidatesForTarget ctx.program decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds) ↔
      branch =
        compileFixedClosureFields site.closureId r.target r.arity r.captures.size r.parameterKinds ++
          site.argumentCode ++
          [.call (.declaration r.function), .localSet decl.fvarId] := by
  have hDispatch :=
    dispatch_matcher_pair_mem_iff site
      (target := r.target) (arity := r.arity) (fixed := r.captures.size) (body := branch)
      unique r.closedIngressTarget
  rw [r.targetName] at hDispatch
  constructor
  · intro hMem
    exact target_branch_eq_saturated_of_mem site r (hDispatch.mp hMem)
  · intro hEq
    subst hEq
    exact hDispatch.mpr (saturated_row_mem_target site r)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
