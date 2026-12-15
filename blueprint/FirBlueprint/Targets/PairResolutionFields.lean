import FirBlueprint.Targets.PairSelectedTarget
import FirBlueprint.Targets.PairKinds
import FirBlueprint.Targets.PairResults
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Identifying fields of any production `SaturatedClosureCallSite` and
`SaturatedClosureCallResolution` for `applyPair` on `q.callerEnv` and
`q.liveHeap q.owners` whenever `ctx.program = q.source`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- Any saturated call site for `applyPair` in `q.callerEnv` targets the
closure variable `c`. -/
private theorem callSite_closureId {ctx : Fir.Wasm.Context}
    (site : SaturatedClosureCallSite ctx applyPair q.callerEnv) :
    site.closureId = c := by
  have shape := site.valueEq
  change LCNF.LetValue.fvar c #[.fvar p] =
    (LCNF.LetValue.fvar site.closureId site.args : LCNF.LetValue .impure) at shape
  exact (LCNF.LetValue.fvar.inj shape).1.symm

/-- Any saturated call site for `applyPair` in `q.callerEnv` passes the single
argument variable `p`. -/
private theorem callSite_args {ctx : Fir.Wasm.Context}
    (site : SaturatedClosureCallSite ctx applyPair q.callerEnv) :
    site.args = #[.fvar p] := by
  have shape := site.valueEq
  change LCNF.LetValue.fvar c #[.fvar p] =
    (LCNF.LetValue.fvar site.closureId site.args : LCNF.LetValue .impure) at shape
  exact (LCNF.LetValue.fvar.inj shape).2.symm

/-- Any saturated call site for `applyPair` in `q.callerEnv` looks up heap
location `0` as its source closure value. -/
private theorem callSite_sourceClosure {ctx : Fir.Wasm.Context}
    (site : SaturatedClosureCallSite ctx applyPair q.callerEnv) :
    site.sourceClosure = .object (.heap 0) := by
  have found := site.sourceLookup
  rw [q.callSite_closureId site] at found
  have self : lookup q.callerEnv c = some (.object (.heap 0)) := rfl
  rw [self] at found
  exact (Option.some.inj found).symm

/-- Any saturated call site for `applyPair` in `q.callerEnv` supplies the exact
semantic argument array `#[q.right]`. -/
private theorem callSite_semanticArgs {ctx : Fir.Wasm.Context}
    (site : SaturatedClosureCallSite ctx applyPair q.callerEnv) :
    site.semanticArgs = #[q.right] := by
  have evaluated := site.argumentsEvaluated
  rw [q.callSite_args site] at evaluated
  have expected : evalArgs q.callerEnv #[.fvar p] = .ok #[q.right] := by
    have hLookup : lookup q.callerEnv p = some q.right := rfl
    simp [evalArgs, evalArg, hLookup]
  rw [expected] at evaluated
  exact (Except.ok.inj evaluated).symm

/-- Any saturated call site for `applyPair` in `q.callerEnv` has checked result
ABI kind `.tobject`. -/
private theorem callSite_resultKind {ctx : Fir.Wasm.Context}
    (site : SaturatedClosureCallSite ctx applyPair q.callerEnv) :
    site.resultKind = .tobject := by
  have kind := site.kindEq
  have expected : checkedAbiKind applyPair.type = .ok .tobject := by
    simp [applyPair, letDecl, ty, checkedAbiKind, abiKind, abiKind?_tobject,
      Bind.bind, Except.bind, pure, Except.pure]
  rw [expected] at kind
  exact (Except.ok.inj kind).symm

/-- Any saturated resolution of `applyPair` on `q.liveHeap q.owners` resolves
to exact heap location `0`. -/
private theorem resolution_location {ctx : Fir.Wasm.Context}
    {site : SaturatedClosureCallSite ctx applyPair q.callerEnv}
    (res : SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site) :
    res.location = 0 := by
  have sourceEq := res.sourceClosureEq
  rw [q.callSite_sourceClosure site] at sourceEq
  exact (ObjectRef.heap.inj (Value.object.inj sourceEq)).symm

/-- Any saturated resolution of `applyPair` on `q.liveHeap q.owners` resolves
to the exact live singleton closure cell. -/
private theorem resolution_cell {ctx : Fir.Wasm.Context}
    {site : SaturatedClosureCallSite ctx applyPair q.callerEnv}
    (res : SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site) :
    res.cell = { semanticClosureCell `project 2 #[q.left] with rc := q.owners } := by
  have found := res.cellFound
  rw [q.resolution_location res] at found
  exact (Option.some.inj found).symm

/-- Any saturated resolution of `applyPair` on `q.liveHeap q.owners` has exact
captures `#[q.left]`. -/
theorem resolution_captures {ctx : Fir.Wasm.Context}
    {site : SaturatedClosureCallSite ctx applyPair q.callerEnv}
    (res : SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site) :
    res.captures = #[q.left] := by
  have obj := res.cellObjectEq
  rw [q.resolution_cell res] at obj
  exact (HeapObject.closure.inj obj).2.2.symm

/-- Whenever `ctx.program = q.source`, any saturated resolution of `applyPair`
on `q.liveHeap q.owners` has parameter ABI kinds `#[.tobject, .tobject]`. -/
private theorem resolution_parameterKinds {ctx : Fir.Wasm.Context} (same : ctx.program = q.source)
    {site : SaturatedClosureCallSite ctx applyPair q.callerEnv}
    (res : SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site) :
    res.parameterKinds = #[.tobject, .tobject] := by
  have known := res.parametersKnown
  rw [same, q.resolution_target same res] at known
  have expected : declarationParameterKinds? q.source (project q.first) =
      some #[.tobject, .tobject] :=
    project_declarationParameterKinds? q.first q.steps
  rw [expected] at known
  exact (Option.some.inj known).symm

/-- Whenever `ctx.program = q.source`, any saturated resolution of `applyPair`
on `q.liveHeap q.owners` has effective target result kind `.tobject`. -/
theorem resolution_targetResultKind {ctx : Fir.Wasm.Context} (same : ctx.program = q.source)
    {site : SaturatedClosureCallSite ctx applyPair q.callerEnv}
    (res : SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site) :
    res.targetResultKind = .tobject := by
  have result := res.targetResult
  rw [q.resolution_target same res, project_effective_result q.first] at result
  exact (Option.some.inj result).symm

/-- Whenever `ctx.program = q.source`, any saturated resolution of `applyPair`
on `q.liveHeap q.owners` binds the exact callee environment `q.calleeEnv`. -/
theorem resolution_calleeEnv {ctx : Fir.Wasm.Context} (same : ctx.program = q.source)
    {site : SaturatedClosureCallSite ctx applyPair q.callerEnv}
    (res : SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site) :
    res.calleeEnv = q.calleeEnv := by
  have bound := res.parametersBound
  rw [q.resolution_target same res, q.resolution_captures res,
    q.callSite_semanticArgs site] at bound
  have expected : bindParams (project q.first).params (#[q.left] ++ #[q.right]) =
      .ok q.calleeEnv := by
    simp [bindParams, project, decl, param, calleeEnv]
  rw [expected] at bound
  exact (Except.ok.inj bound).symm

/-- Whenever `ctx.program = q.source`, any saturated resolution of `applyPair`
on `q.liveHeap q.owners` enters `.return (if q.first then x else y)`. -/
private theorem resolution_calleeCode {ctx : Fir.Wasm.Context} (same : ctx.program = q.source)
    {site : SaturatedClosureCallSite ctx applyPair q.callerEnv}
    (res : SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site) :
    res.calleeCode = .return (if q.first then x else y) := by
  have body := res.bodyEq
  rw [q.resolution_target same res] at body
  exact (LCNF.DeclValue.code.inj body).symm

/-- Bundled identifying fields of any saturated closure call site and
resolution for `applyPair` on `q.callerEnv` and `q.liveHeap q.owners` when
`ctx.program = q.source`. -/
theorem resolution_fields {ctx : Fir.Wasm.Context} (same : ctx.program = q.source)
    {site : SaturatedClosureCallSite ctx applyPair q.callerEnv}
    (res : SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site) :
    res.location = 0 ∧
      res.captures = #[q.left] ∧
      site.semanticArgs = #[q.right] ∧
      res.target = project q.first ∧
      site.resultKind = .tobject ∧
      res.targetResultKind = .tobject ∧
      res.calleeCode = .return (if q.first then x else y) ∧
      res.calleeEnv = q.calleeEnv ∧
      res.parameterKinds = #[.tobject, .tobject] :=
  ⟨q.resolution_location res,
   q.resolution_captures res,
   q.callSite_semanticArgs site,
   q.resolution_target same res,
   q.callSite_resultKind site,
   q.resolution_targetResultKind same res,
   q.resolution_calleeCode same res,
   q.resolution_calleeEnv same res,
   q.resolution_parameterKinds same res⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
