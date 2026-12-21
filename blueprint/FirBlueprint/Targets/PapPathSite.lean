import FirTalos.ConcreteReuseCapacityCacheCorrectness
import FirBlueprint.Targets.ClosureOrigin

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem compileArg_withClosureCandidates
    (ctx : Fir.Wasm.Context) (candidates? : Option (Array (LCNF.Decl .impure)))
    (arg : LCNF.Arg .impure) :
    Fir.Wasm.compileArg { ctx with closureCandidates? := candidates? } arg =
      Fir.Wasm.compileArg ctx arg := by
  cases arg with
  | erased => rfl
  | fvar _ => rfl
  | type _ h => nomatch h

private theorem compileArgs_withClosureCandidates
    (ctx : Fir.Wasm.Context) (candidates? : Option (Array (LCNF.Decl .impure)))
    (args : Array (LCNF.Arg .impure)) :
    Fir.Wasm.compileArgs { ctx with closureCandidates? := candidates? } args =
      Fir.Wasm.compileArgs ctx args := by
  simp only [Fir.Wasm.compileArgs, compileArg_withClosureCandidates]

/-- Use the same declaration table as lowering with this filter. -/
def selectContext (ctx : Fir.Wasm.Context) (filter : Option (Array Name)) : Fir.Wasm.Context :=
  { ctx with closureCandidates? :=
      filter.map fun names => ctx.program.decls.filter fun d => names.contains d.name }

/-- Change only the table used to compile dispatch. The source operands,
bindings and result are independent of the lowering filter. -/
def selectSite
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    (filter : Option (Array Name))
    (site : SaturatedClosureCallSite ctx decl env) :
    SaturatedClosureCallSite (selectContext ctx filter) decl env where
  closureId := site.closureId
  closureKind := site.closureKind
  sourceClosure := site.sourceClosure
  args := site.args
  argumentCode := site.argumentCode
  argumentKinds := site.argumentKinds
  semanticArgs := site.semanticArgs
  resultKind := site.resultKind
  valueEq := site.valueEq
  kindEq := site.kindEq
  closureCompiled := site.closureCompiled
  argumentsCompiled := by
    rw [selectContext, compileArgs_withClosureCandidates]
    exact site.argumentsCompiled
  argumentsEvaluated := site.argumentsEvaluated
  nonempty := site.nonempty
  sourceLookup := site.sourceLookup
  resultCompiled := site.resultCompiled
  selectedTargetsFromProgram := by
    intro candidate hMem
    cases filter with
    | none => exact hMem
    | some names =>
      simp only [selectContext, Option.map_some, Option.getD_some, Array.toList_filter, List.mem_filter] at hMem
      exact hMem.1

/-- Compiling the application emits the dispatch for that same filter. -/
theorem compileLetValue_selectSite
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    (filter : Option (Array Name))
    (site : SaturatedClosureCallSite ctx decl env) :
    Fir.Wasm.compileLetValue (selectContext ctx filter) decl =
      .ok (Fir.Wasm.compileClosureDispatch (selectContext ctx filter)
        decl.fvarId site.closureId site.resultKind site.argumentCode
        site.argumentKinds) := by
  let site' := selectSite filter site
  simp only [Fir.Wasm.compileLetValue, Fir.Wasm.letValueKind, site'.valueEq,
    site'.kindEq, site'.closureCompiled, site'.argumentsCompiled,
    site'.nonempty, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
    pure, Except.pure]
  rfl

/-- Transport a `SaturatedClosureCallResolution` into the candidate-filtered
context when every live closure in `rt` has its function name in `names`.
Does not require `NamesUnique`. -/
def selectResolution
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {rt : RuntimeState}
    (names : Array Name)
    (site : SaturatedClosureCallSite ctx decl env)
    (liveClosed :
      ∀ l cell fn arity caps,
        findCell? rt.heap l = some cell →
        cell.live = true →
        cell.object = .closure fn arity caps →
        fn ∈ names)
    (r : SaturatedClosureCallResolution ctx rt site) :
    SaturatedClosureCallResolution
      { ctx with
        closureCandidates? :=
          some (ctx.program.decls.filter fun d => names.contains d.name) }
      rt (selectSite names site) where
  location := r.location
  cell := r.cell
  function := r.function
  arity := r.arity
  captures := r.captures
  target := r.target
  parameterKinds := r.parameterKinds
  targetResultKind := r.targetResultKind
  calleeEnv := r.calleeEnv
  calleeCode := r.calleeCode
  sourceClosureEq := r.sourceClosureEq
  cellFound := r.cellFound
  cellLive := r.cellLive
  cellObjectEq := r.cellObjectEq
  targetFound := r.targetFound
  parametersKnown := r.parametersKnown
  arityEq := r.arityEq
  saturated := r.saturated
  argumentsRefine := r.argumentsRefine
  targetResult := r.targetResult
  targetResultRefines := r.targetResultRefines
  bodyEq := r.bodyEq
  parametersBound := r.parametersBound
  closedIngressTarget := by
    have hTargetMem : r.target ∈ ctx.program.decls.toList :=
      site.selectedTargetsFromProgram r.closedIngressTarget
    have hFnMem : r.function ∈ names :=
      liveClosed r.location r.cell r.function r.arity r.captures
        r.cellFound r.cellLive r.cellObjectEq
    have hContains : names.contains r.target.name = true := by
      rw [r.targetName]
      exact Array.contains_iff_mem.mpr hFnMem
    simp only [Option.getD_some, Array.toList_filter, List.mem_filter]
    exact ⟨hTargetMem, hContains⟩

/-- Transport a `SaturatedClosureCallResolution` from the candidate-filtered
context back to a generic (`closureCandidates? = none`) context. Does not
require `NamesUnique`. -/
def unselectResolution
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {rt : RuntimeState}
    (names : Array Name)
    (site : SaturatedClosureCallSite ctx decl env)
    (generic : ctx.closureCandidates? = none)
    (r : SaturatedClosureCallResolution
      { ctx with
        closureCandidates? :=
          some (ctx.program.decls.filter fun d => names.contains d.name) }
      rt (selectSite names site)) :
    SaturatedClosureCallResolution ctx rt site where
  location := r.location
  cell := r.cell
  function := r.function
  arity := r.arity
  captures := r.captures
  target := r.target
  parameterKinds := r.parameterKinds
  targetResultKind := r.targetResultKind
  calleeEnv := r.calleeEnv
  calleeCode := r.calleeCode
  sourceClosureEq := r.sourceClosureEq
  cellFound := r.cellFound
  cellLive := r.cellLive
  cellObjectEq := r.cellObjectEq
  targetFound := r.targetFound
  parametersKnown := r.parametersKnown
  arityEq := r.arityEq
  saturated := r.saturated
  argumentsRefine := r.argumentsRefine
  targetResult := r.targetResult
  targetResultRefines := r.targetResultRefines
  bodyEq := r.bodyEq
  parametersBound := r.parametersBound
  closedIngressTarget := by
    rw [generic]
    exact (selectSite names site).selectedTargetsFromProgram r.closedIngressTarget

/-- Saturated closure call resolution is preserved and reflected by candidate
filtering whenever `ctx` is generic and every live closure in `rt` is named in
`names`. Does not require `NamesUnique`. -/
theorem resolution_iff_selectSite
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {rt : RuntimeState}
    (names : Array Name)
    (site : SaturatedClosureCallSite ctx decl env)
    (generic : ctx.closureCandidates? = none)
    (liveClosed :
      ∀ l cell fn arity caps,
        findCell? rt.heap l = some cell →
        cell.live = true →
        cell.object = .closure fn arity caps →
        fn ∈ names) :
    Nonempty (SaturatedClosureCallResolution ctx rt site) ↔
      Nonempty (SaturatedClosureCallResolution
        { ctx with
          closureCandidates? :=
            some (ctx.program.decls.filter fun d => names.contains d.name) }
        rt (selectSite names site)) :=
  ⟨fun ⟨r⟩ => ⟨selectResolution names site liveClosed r⟩,
    fun ⟨r⟩ => ⟨unselectResolution names site generic r⟩⟩

/-- `ClosureHeap (ClosureOrigin ctx.program names)` specialization of
`resolution_iff_selectSite`. -/
theorem resolution_iff_selectSite_of_closureOrigin
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {rt : RuntimeState}
    (names : Array Name)
    (site : SaturatedClosureCallSite ctx decl env)
    (generic : ctx.closureCandidates? = none)
    (heapOrigin : ClosureHeap (ClosureOrigin ctx.program names) rt.heap) :
    Nonempty (SaturatedClosureCallResolution ctx rt site) ↔
      Nonempty (SaturatedClosureCallResolution
        { ctx with
          closureCandidates? :=
            some (ctx.program.decls.filter fun d => names.contains d.name) }
        rt (selectSite names site)) :=
  resolution_iff_selectSite names site generic fun l cell fn arity caps found live obj =>
    Array.contains_iff_mem.mp (heapOrigin l cell fn arity caps found live obj).1

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
