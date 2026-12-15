import FirBlueprint.Targets.ObjectBoundaryKinds
import FirBlueprint.Targets.ObjectBoundarySite
import FirBlueprint.Targets.ObjectBoundaryResolution
import FirBlueprint.Targets.ObjectBoundaryAdmission
import FirBlueprint.Targets.ObjectBoundaryDispatch
import FirBlueprint.Targets.CallMatcherCriterion
import Batteries.Tactic.OpenPrivate
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

open private compileClosureCandidatesForTarget_shape from FirBlueprint.Targets.ObjectBoundaryDispatch

variable (a b : UInt64)

/-- The exact saturated test is present in all four cases, regardless of
the result binder or the parameter that receives the second tag. -/
theorem target_hasCallMatcher :
    HasCallMatcher (s.site a b) s.target 2 1 := by
  change ∃ body, ([.localGet c, .call (.runtime (.closureMatches s.target.name 2 1))], body) ∈
    compileClosureCandidatesForTarget s.source r c (kind s.taggedBinder)
      [.localGet p] #[.tobject] s.target
  rw [compileClosureCandidatesForTarget_shape s s.target s.taggedParam s.taggedParam
    s.target_declarationParameterKinds? s.target_effectiveDeclarationResultKind?]
  exact ⟨_, .tail _ (.head _)⟩

/-- The suffix comparison rejects a tagged parameter. With a general
parameter the effective result is general and the result comparison
rejects a tagged binder. -/
theorem target_callRefinement_iff :
    CallRefinement (s.site a b) s.target #[.tobject, kind s.taggedParam] 1 ↔
      s.taggedParam = false ∧ s.taggedBinder = false := by
  unfold CallRefinement
  rw [s.target_effectiveDeclarationResultKind?]
  change (kindsRefine #[.tobject] (#[.tobject, kind s.taggedParam].extract 1 2) = true ∧
    ∃ result, some (kind s.taggedParam) = some result ∧
      result.refines (kind s.taggedBinder) = true) ↔ _
  cases s.taggedParam <;> cases s.taggedBinder <;>
    simp [kind, kindsRefine, AbiKind.refines]

/-- Every possible reconstruction uses the same site, so a change of
witness cannot avoid the two comparisons. -/
theorem callResolution_iff
    (other : SaturatedClosureCallSite s.ctx s.call (pair a b).callerEnv) :
    Nonempty (SaturatedClosureCallResolution s.ctx ((pair a b).liveHeap 1) other) ↔
      s.taggedParam = false ∧ s.taggedBinder = false := by
  rw [closure_site_unique other (s.site a b)]
  exact (s.resolution_iff_callRefinement a b _ rfl rfl rfl
    s.target_declarationParameterKinds?).trans (s.target_callRefinement_iff a b)

theorem sourceAdmissionSafeAt_iff
    {sym : Fir.Wasm.Module} {impl : ExternalImpl}
    {result : AbiKind} {facts : ReuseCapacityFacts} {state : MachineState} :
    ConcreteStructuredSourceAdmissionSafeAt s.ctx sym impl result facts
      ((pair a b).liveHeap 1) (pair a b).callerEnv state (.let s.call (.return r)) ↔
      s.taggedParam = false ∧ s.taggedBinder = false := by
  rw [s.call_sourceAdmissionSafeAt_iff a b]
  constructor
  · rintro ⟨site, resolution⟩
    exact (s.callResolution_iff a b site).mp resolution
  · intro bothFalse
    exact ⟨s.site a b, (s.callResolution_iff a b (s.site a b)).mpr bothFalse⟩


/-- A constructor schema cannot change the call rule at this focus. -/
theorem schemaAdmission_iff
    (schema : ConstructorSchema) (sym : Fir.Wasm.Module) (impl : ExternalImpl)
    (facts : ReuseCapacityFacts) :
    ConcreteStructuredSchemaSourceAdmissionSafeAt schema s.ctx sym impl (kind s.taggedBinder)
      facts (s.atCall a b).runtime (s.atCall a b).env (s.atCall a b) (.let s.call (.return r)) ↔
      s.taggedParam = false ∧ s.taggedBinder = false := by
  constructor
  · intro h
    cases h with
    | legacy safe _ => exact (s.sourceAdmissionSafeAt_iff a b).mp safe
  · intro h
    exact .legacy ((s.sourceAdmissionSafeAt_iff a b).mpr h) trivial

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
