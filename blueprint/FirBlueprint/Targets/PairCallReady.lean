import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairKinds
import FirBlueprint.Targets.PairResults
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Direct construction of the production `SaturatedClosureCallSite` and
`SaturatedClosureCallResolution` for `applyPair` in `PairProgram.Invocation`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem checkedAbiKind_tobject :
    checkedAbiKind LCNF.ImpureType.tobject = .ok .tobject := by
  simp [checkedAbiKind, abiKind, abiKind?_tobject, Bind.bind, Except.bind, pure, Except.pure]

private theorem findDecl?_project :
    q.callerContext.program.findDecl? `project = some (project q.first) := by
  simp [callerContext, source, program, Fir.LeanIR.Program.findDecl?, project, decl]

/-- Production `SaturatedClosureCallSite` for `applyPair` in `q.callerContext`
and `q.callerEnv`. -/
def callSite : SaturatedClosureCallSite q.callerContext applyPair q.callerEnv where
  closureId := c
  closureKind := .tobject
  sourceClosure := .object (.heap 0)
  args := #[.fvar p]
  argumentCode := [.localGet p]
  argumentKinds := #[.tobject]
  semanticArgs := #[q.right]
  resultKind := .tobject
  valueEq := rfl
  kindEq := checkedAbiKind_tobject
  closureCompiled := rfl
  argumentsCompiled := rfl
  argumentsEvaluated := by
    have hLookup : lookup q.callerEnv p = some q.right := rfl
    simp [evalArgs, evalArg, hLookup]
  nonempty := rfl
  sourceLookup := rfl
  resultCompiled := rfl
  selectedTargetsFromProgram := fun h => h

/-- Production `SaturatedClosureCallResolution` for `q.callSite` in the live
closure heap `q.liveHeap q.owners`, using `PairKinds`, `PairResults`, and
`closedIngressTarget` membership. -/
def callResolution :
    SaturatedClosureCallResolution q.callerContext (q.liveHeap q.owners) q.callSite where
  location := 0
  cell := { semanticClosureCell `project 2 #[q.left] with rc := q.owners }
  function := `project
  arity := 2
  captures := #[q.left]
  target := project q.first
  parameterKinds := #[.tobject, .tobject]
  targetResultKind := .tobject
  calleeEnv := q.calleeEnv
  calleeCode := .return (if q.first then x else y)
  sourceClosureEq := rfl
  cellFound := rfl
  cellLive := rfl
  cellObjectEq := rfl
  targetFound := q.findDecl?_project
  parametersKnown := project_declarationParameterKinds? q.first q.steps
  arityEq := rfl
  saturated := rfl
  argumentsRefine := by
    simp [callSite, kindsRefine, AbiKind.refines]
  targetResult := project_effective_result q.first
  targetResultRefines := rfl
  bodyEq := rfl
  parametersBound := by
    simp [bindParams, project, decl, param, calleeEnv, callSite]
  closedIngressTarget := by
    simp [callerContext, source, program]

/-- Every `PairProgram.Invocation` admits a production `SaturatedClosureCallSite`
for `applyPair` and a corresponding `SaturatedClosureCallResolution` in
`q.liveHeap q.owners`. -/
theorem callReady :
    ∃ site : SaturatedClosureCallSite q.callerContext applyPair q.callerEnv,
      Nonempty (SaturatedClosureCallResolution q.callerContext (q.liveHeap q.owners) site) :=
  ⟨q.callSite, ⟨q.callResolution⟩⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
