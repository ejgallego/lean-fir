import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteStructuredValidation

/-! No source-admission constructor admits a partial application declaration
once direct reuse-budgeted admission is excluded. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Given `decl.value = .pap fn args` and `¬ ReuseBudgetedDirectSupported ctx facts decl`,
no constructor of `ConcreteStructuredSourceAdmissionSafeAt` can hold at `.let decl k`. -/
theorem pap_not_sourceAdmissionSafeAt
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {impl : ExternalImpl}
    {kind : AbiKind} {facts : ReuseCapacityFacts} {rt : RuntimeState}
    {env : Env} {s : MachineState}
    {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {fn : Name} {args : Array (LCNF.Arg .impure)}
    (pap : decl.value = .pap fn args)
    (notDirect : ¬ ReuseBudgetedDirectSupported ctx facts decl) :
    ¬ ConcreteStructuredSourceAdmissionSafeAt ctx sm impl kind facts rt env s (.let decl k) := by
  intro safe
  cases safe with
  | directLet supported =>
    exact notDirect supported
  | pureExternal supported =>
    rcases supported with h | h | h <;> cases h <;> simp_all
  | directCall site =>
    cases pap.symm.trans site.valueEq
  | saturatedCall site _ =>
    cases pap.symm.trans site.valueEq
  | lazy call _ _ =>
    cases call
    simp_all

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
