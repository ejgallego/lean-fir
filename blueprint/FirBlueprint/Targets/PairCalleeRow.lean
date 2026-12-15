import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairSupportedRows
import FirBlueprint.Targets.PairCallIndex
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Static callee-row classification for any `ConcreteGeneratedInternalDeclaration`
of `project q.first` in `PairProgram.Invocation.source`. Given only the generated
internal declaration row and supported lowering of `q.source`, the symbolic
function is `projectRow q.first`, the adapted Wasm body loads parameter `0` or
`1` and returns, and the source body is the exact projection return. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- Any `ConcreteGeneratedInternalDeclaration` for `project q.first` in a
supported lowering of `q.source` has symbolic function `projectRow q.first`,
adapted Wasm body `[.localGet (if q.first then 0 else 1), .ret]`, and source
body `.return (if q.first then x else y)`. -/
theorem callee_row
    {ctx : Fir.Wasm.Context} {code : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    (row : ConcreteGeneratedInternalDeclaration q.source (project q.first)
      ctx code sym fn target)
    (lowered : Fir.Wasm.lowerSupported q.source = .ok sym) :
    fn = projectRow q.first ∧
      row.targetFunction.body = [.localGet (if q.first then 0 else 1), .ret] ∧
      code = .return (if q.first then x else y) := by
  have hFnMem : fn ∈ sym.functions := by
    obtain ⟨inBounds, eq⟩ := Array.getElem?_eq_some_iff.mp row.sourceFunctionFound
    rw [← eq]
    exact Array.getElem_mem inBounds
  have hFnCases : fn = projectRow q.first ∨ fn = entryRow q.steps := by
    rw [q.lowered_functions lowered] at hFnMem
    simpa using hFnMem
  have hFn : fn = projectRow q.first := by
    rcases hFnCases with hEq | hEq
    · exact hEq
    · have hName := row.sourceFunctionName
      rw [hEq] at hName
      change (`main : Name) = `project at hName
      exact absurd hName (by decide)
  let targetFn := row.targetFunction
  have hAdapted : FirTalos.function sym fn = .ok targetFn := row.functionAdapted
  rw [hFn] at hAdapted
  have hTargetBody :
      row.targetFunction.body = [.localGet (if q.first then 0 else 1), .ret] :=
    by
      rw [q.adapt_projectRow] at hAdapted
      exact congrArg Wasm.Function.body (Except.ok.inj hAdapted).symm
  have hCode : code = .return (if q.first then x else y) := by
    have hBody := row.declarationBody
    change LCNF.DeclValue.code (.return (if q.first then x else y)) = .code code at hBody
    exact (LCNF.DeclValue.code.inj hBody).symm
  exact ⟨hFn, hTargetBody, hCode⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
