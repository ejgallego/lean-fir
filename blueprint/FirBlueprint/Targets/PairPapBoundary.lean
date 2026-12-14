import FirBlueprint.Targets.PairPapDirect
import FirBlueprint.Targets.PairPapAdmission
open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- No current-step admission constructor admits a partial-application `let`
binding: `directLet` excludes PAPs, and every other `let` branch requires an
`.fap` or `.fvar` value. -/
theorem pap_not_codeStepAdmission
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {impl : ExternalImpl}
    {result : AbiKind} {facts : ReuseCapacityFacts} {runtime : RuntimeState}
    {env : Env} {cost : Nat}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    {fn : Name} {args : Array (LCNF.Arg .impure)}
    (hPap : decl.value = .pap fn args) :
    ¬ ConcreteStructuredCodeStepAdmission ctx sym impl result facts runtime env cost
      (.let decl tail) := by
  intro step
  cases step with
  | directLet supported => exact pap_not_reuseBudgetedDirectSupported hPap supported
  | pureExternal supported =>
      rcases supported with h | h | h <;> cases h <;> simp_all
  | directCall site => exact absurd (hPap.symm.trans site.valueEq) (by simp)
  | saturatedCall site => exact absurd (hPap.symm.trans site.valueEq) (by simp)
  | lazyHit call => cases call; simp_all
  | lazyMiss call =>
      cases call with
      | intro call _ => cases call; simp_all
  | _ => rename_i h; cases h

/-- Schema-aware step admission adds only object-field mutation arms, so it
likewise rejects every partial-application `let` binding. -/
theorem pap_not_schemaCodeStepAdmission
    {schema : ConstructorSchema} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {impl : ExternalImpl} {result : AbiKind} {facts : ReuseCapacityFacts}
    {runtime : RuntimeState} {env : Env} {cost : Nat}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    {fn : Name} {args : Array (LCNF.Arg .impure)}
    (hPap : decl.value = .pap fn args) :
    ¬ ConcreteStructuredSchemaCodeStepAdmission schema ctx sym impl result facts
      runtime env cost (.let decl tail) := by
  intro step
  cases step with
  | legacy admitted _ => exact pap_not_codeStepAdmission hPap admitted

/-- Schema-aware source admission safety likewise rejects every
partial-application `let` binding. -/
theorem pap_not_schemaSourceAdmissionSafeAt
    {schema : ConstructorSchema} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {impl : ExternalImpl} {result : AbiKind} {facts : ReuseCapacityFacts}
    {runtime : RuntimeState} {env : Env} {source : MachineState}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    {fn : Name} {args : Array (LCNF.Arg .impure)}
    (hPap : decl.value = .pap fn args) :
    ¬ ConcreteStructuredSchemaSourceAdmissionSafeAt schema ctx sym impl result facts
      runtime env source (.let decl tail) := by
  intro safe
  cases safe with
  | legacy inner _ => exact pap_not_sourceAdmissionSafeAt hPap (pap_not_reuseBudgetedDirectSupported hPap) inner

/-- Consequently, the entry body `body q.steps` of `q` has no
`ConcreteStructuredCodeStepAdmission` at its opening PAP binding. -/
theorem body_not_codeStepAdmission (q : Invocation)
    {sym : Fir.Wasm.Module} {impl : ExternalImpl} {result : AbiKind}
    {facts : ReuseCapacityFacts} {runtime : RuntimeState} {env : Env} {cost : Nat} :
    ¬ ConcreteStructuredCodeStepAdmission q.callerContext sym impl result facts
      runtime env cost (body q.steps) :=
  pap_not_codeStepAdmission rfl

/-- Likewise, `body q.steps` is not admitted by
`ConcreteStructuredSourceAdmissionSafeAt`. -/
theorem body_not_sourceAdmissionSafeAt (q : Invocation)
    {sym : Fir.Wasm.Module} {impl : ExternalImpl} {result : AbiKind}
    {facts : ReuseCapacityFacts} {runtime : RuntimeState} {env : Env}
    {source : MachineState} :
    ¬ ConcreteStructuredSourceAdmissionSafeAt q.callerContext sym impl result facts
      runtime env source (body q.steps) :=
  pap_not_sourceAdmissionSafeAt rfl (q.capture_not_reuseBudgetedDirectSupported _)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
