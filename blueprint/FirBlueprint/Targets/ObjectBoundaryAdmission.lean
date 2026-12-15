import FirBlueprint.Targets.ObjectBoundary
import FirTalos.ConcreteStructuredValidation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)
variable (a b : UInt64)

/-- The only possible admission rule for the nonempty variable call is
a saturated call with a resolution in the current heap. -/
theorem call_sourceAdmissionSafeAt_iff
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {impl : ExternalImpl}
    {result : AbiKind} {facts : ReuseCapacityFacts} {state : MachineState} :
    ConcreteStructuredSourceAdmissionSafeAt ctx sym impl result facts
      ((pair a b).liveHeap 1) (pair a b).callerEnv state (.let s.call (.return r)) ↔
    (∃ site : SaturatedClosureCallSite ctx s.call (pair a b).callerEnv,
      Nonempty (SaturatedClosureCallResolution ctx ((pair a b).liveHeap 1) site)) := by
  constructor
  · intro safe
    cases safe with
    | saturatedCall site resolution => exact ⟨site, ⟨resolution⟩⟩
    | directLet supported =>
        simp only [ReuseBudgetedDirectSupported, ReuseConstructorBoxSupported,
          ReuseReadOnlyConstructorSupported, ReuseReadOnlySupported,
          ReuseAliasSupported] at supported
        rcases supported with ((((((h | h) | h | h | h | h) | h | h) | h) | h) | h | h)
        all_goals cases h; simp_all [call, letDecl]
    | pureExternal supported =>
        rcases supported with h | h | h <;> cases h <;> simp_all [call, letDecl]
    | directCall site =>
        cases site.valueEq
    | lazy call =>
        cases call with
        | intro eq => cases eq
  · rintro ⟨site, ⟨resolution⟩⟩
    exact .saturatedCall site resolution


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
