import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteStructuredValidation

/-! Return-value safety and source admission for the two return states of
`PairProgram.Invocation`: `q.inside` (inside `project`) and `q.resumed`
(after binding the closure call result in `main`). Both return values are
reconstructed from environment lookups as `.tobject` semantic bindings, with no
target execution hypotheses. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem answer_tobject : SemanticValueAtAbi .tobject q.answer := by
  unfold answer left right
  cases q.first <;> exact .tobject _

private theorem inside_returnLookup :
    lookup q.inside.env (if q.first then x else y) = some q.answer := by
  unfold inside calleeEnv answer left right
  cases q.first <;> rfl

private theorem resumed_returnLookup :
    lookup q.resumed.env r = some q.answer := by
  rfl

theorem inside_returnSemanticBinding :
    SemanticBindingAtAbi q.inside.env (if q.first then x else y) .tobject := by
  intro value found
  rw [q.inside_returnLookup] at found
  cases Option.some.inj found
  exact q.answer_tobject

theorem resumed_returnSemanticBinding :
    SemanticBindingAtAbi q.resumed.env r .tobject := by
  intro value found
  rw [q.resumed_returnLookup] at found
  cases Option.some.inj found
  exact q.answer_tobject

theorem inside_returnValueSafe :
    ConcreteStructuredReturnValueSafeAt .tobject q.inside :=
  ConcreteStructuredReturnValueSafeAt.of_semanticBinding rfl q.inside_returnSemanticBinding

theorem resumed_returnValueSafe :
    ConcreteStructuredReturnValueSafeAt .tobject q.resumed :=
  ConcreteStructuredReturnValueSafeAt.of_semanticBinding rfl q.resumed_returnSemanticBinding

theorem inside_sourceAdmissionSafe
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {externals : ExternalImpl} {facts : ReuseCapacityFacts}
    {rt : RuntimeState} {env : Env} {code : LCNF.Code .impure}
    (control : q.inside.control = .code code) :
    ConcreteStructuredSourceAdmissionSafeAt ctx sym externals .tobject
      facts rt env q.inside code := by
  cases Control.code.inj control
  exact .ret q.inside_returnValueSafe

theorem resumed_sourceAdmissionSafe
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {externals : ExternalImpl} {facts : ReuseCapacityFacts}
    {rt : RuntimeState} {env : Env} {code : LCNF.Code .impure}
    (control : q.resumed.control = .code code) :
    ConcreteStructuredSourceAdmissionSafeAt ctx sym externals .tobject
      facts rt env q.resumed code := by
  cases Control.code.inj control
  exact .ret q.resumed_returnValueSafe

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
