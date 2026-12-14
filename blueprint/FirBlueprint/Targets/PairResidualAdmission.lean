import FirBlueprint.Targets.PairSelectedTarget
import FirBlueprint.Targets.PairReturnReady
import FirBlueprint.Targets.PairPreservation
import FirBlueprint.Targets.PairRetention
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairProgramReturn
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


variable (q : Invocation)

variable {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {impl : ExternalImpl}
  {facts : ReuseCapacityFacts} {s : MachineState} {code : LCNF.Code .impure}

/-- No alternative rule can justify this variable call with a nonempty argument. -/
theorem application_iff :
    ConcreteStructuredSourceAdmissionSafeAt ctx sym impl .tobject facts (q.liveHeap q.owners)
      q.callerEnv (q.counted q.owners []) (.let applyPair (.return r)) ↔
    (∃ site : SaturatedClosureCallSite ctx applyPair q.callerEnv,
      Nonempty (SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site)) := by
  constructor
  · intro h
    cases h with
    | saturatedCall site resolution => exact ⟨site, ⟨resolution⟩⟩
    | directLet supported =>
      simp only [ReuseBudgetedDirectSupported, ReuseConstructorBoxSupported,
        ReuseReadOnlyConstructorSupported, ReuseReadOnlySupported, ReuseAliasSupported] at supported
      rcases supported with ((((((h | h) | h | h | h | h) | h | h) | h) | h) | h | h)
      all_goals cases h; simp_all [applyPair, letDecl]
    | pureExternal supported =>
      rcases supported with h | h | h <;> cases h <;> simp_all [applyPair, letDecl]
    | directCall site => cases site.valueEq
    | lazy call => cases call with | intro eq => cases eq
  · rintro ⟨site, ⟨resolution⟩⟩
    exact .saturatedCall site resolution

theorem residual_admission_iff (inv : q.Residual s) (control : s.control = .code code) :
    ConcreteStructuredSourceAdmissionSafeAt ctx sym impl .tobject facts s.runtime s.env s code ↔
    (s = q.counted q.owners [] →
      ∃ site : SaturatedClosureCallSite ctx applyPair q.callerEnv,
        Nonempty (SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site)) := by
  constructor
  · rintro safe rfl
    cases Control.code.inj control
    exact q.application_iff.mp safe
  · intro resolve
    cases inv with
    | counts n rest pos fits b =>
      cases Control.code.inj control
      cases rest with
      | nil =>
        have same : n = q.owners := Option.some.inj b
        subst n
        exact q.application_iff.mpr (resolve rfl)
      | cons change rest =>
        rcases change with ⟨inc, amount⟩
        cases inc
        · exact .decOrdinary
        · exact .incOrdinary
    | inside => exact q.inside_sourceAdmissionSafe control
    | resumed => exact q.resumed_sourceAdmissionSafe control
    | pending | yielded | finished => cases control

theorem residual_finite (inv : q.Residual s) (control : s.control = .code code) :
    ConcreteStructuredFiniteRuntimeSafeAt ctx s.runtime s.env code := by
  cases inv with
  | counts n rest pos fits b =>
    cases Control.code.inj control
    cases rest with
    | nil =>
      have same : n = q.owners := Option.some.inj b
      subst n
      exact q.let_finiteRuntimeSafe _ _ _ _
    | cons change rest =>
      rcases change with ⟨inc, amount⟩
      cases inc
      · trivial
      · have fits := (q.counted_inc_next_invariant pos fits b).2.1
        intro v loc cell lookup eq found
        cases lookup
        cases eq
        cases found
        exact fits
  | inside | resumed => cases Control.code.inj control; trivial
  | pending | yielded | finished => cases control

/-- The selected list may omit the entry point itself. At every residual
code state, the target required by coverage suffices. -/
theorem filtered_admission {names : Array Name} (covers : PapCoverage q.source (some names))
    (inv : q.Residual s) (control : s.control = .code code) :
    ConcreteStructuredSourceAdmissionSafeAt (q.selectedContext names) sym impl .tobject facts
      s.runtime s.env s code :=
  (q.residual_admission_iff inv control).mpr fun _ => (q.selected_resolution names).mpr covers

theorem call_admission_iff (names : Array Name) :
    ConcreteStructuredSourceAdmissionSafeAt (q.selectedContext names) sym impl .tobject
      facts (q.liveHeap q.owners) q.callerEnv (q.counted q.owners [])
      (.let applyPair (.return r)) ↔ PapCoverage q.source (some names) :=
  q.application_iff.trans (q.selected_resolution names)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
