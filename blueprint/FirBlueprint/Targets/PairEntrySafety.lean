import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairInvoke
import FirBlueprint.Targets.PairPreservation
import FirBlueprint.Targets.PairCallReady
import FirBlueprint.Targets.PairResidualAdmission
import FirBlueprint.Targets.PairPapBoundary

/-! Sharp finite runtime safety and exact source-admission boundary across
every reached source-code state of `PairProgram.Invocation`, including the
opening partial application at step `1`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem reached_code_step_one
    {impl : ExternalImpl} {s : MachineState} {code : LCNF.Code .impure}
    (steps : ExecSteps impl 1 q.start s)
    (control : s.control = .code code) :
    s = q.initialBody ∧ code = body q.steps := by
  cases steps with
  | step enter rest =>
    simp only [executeStep, q.start_step] at enter
    cases enter
    cases rest
    exact ⟨rfl, (Control.code.inj control).symm⟩

/-- Every reached source-code state of `q`, including the opening partial
application at step `1`, satisfies `ConcreteStructuredFiniteRuntimeSafeAt`
for any lowering context `ctx`. -/
theorem reached_finiteRuntimeSafe
    {ctx : Fir.Wasm.Context} {impl : ExternalImpl}
    {k : Nat} {s : MachineState} {code : LCNF.Code .impure}
    (steps : ExecSteps impl k q.start s)
    (control : s.control = .code code) :
    ConcreteStructuredFiniteRuntimeSafeAt ctx s.runtime s.env code := by
  cases k with
  | zero =>
    cases steps
    cases control
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨rfl, rfl⟩ := q.reached_code_step_one steps control
      intro site
      cases site.valueEq
    | succ k =>
      exact q.residual_finite (q.after_allocation steps) control

/-- Among reached source-code states of `q`, `ConcreteStructuredSourceAdmissionSafeAt`
in `q.callerContext` fails if and only if the trace is at step `1` (the opening
partial application `body q.steps`). -/
theorem reached_admission_failure_iff
    {sym : Fir.Wasm.Module} {impl : ExternalImpl}
    {facts : ReuseCapacityFacts} {k : Nat}
    {s : MachineState} {code : LCNF.Code .impure}
    (steps : ExecSteps impl k q.start s)
    (control : s.control = .code code) :
    k = 1 ↔
      ¬ ConcreteStructuredSourceAdmissionSafeAt q.callerContext sym impl .tobject
        facts s.runtime s.env s code := by
  cases k with
  | zero =>
    cases steps
    cases control
  | succ k =>
    cases k with
    | zero =>
      obtain ⟨rfl, rfl⟩ := q.reached_code_step_one steps control
      exact ⟨fun _ => q.body_not_sourceAdmissionSafeAt, fun _ => rfl⟩
    | succ k =>
      have safe :
          ConcreteStructuredSourceAdmissionSafeAt q.callerContext sym impl .tobject
            facts s.runtime s.env s code :=
        (q.residual_admission_iff (q.after_allocation steps) control).mpr fun _ => q.callReady
      exact ⟨(fun h => nomatch h), fun notSafe => absurd safe notSafe⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
