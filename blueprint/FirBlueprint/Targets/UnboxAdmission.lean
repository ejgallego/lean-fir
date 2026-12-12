import FirBlueprint.Targets.UnboxRoundTrip

/-! No direct declaration family used here admits even the generated,
successfully executed unbox instruction. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.UnboxFrame

variable {decl : LCNF.LetDecl .impure} {id : FVarId}

theorem excluded {ctx : Fir.Wasm.Context} (op : decl.value = .unbox id) :
    ¬ OwnershipBudgetedDirectSupported ctx decl := by
  rintro (h | h)
  · rcases h with h | h | h | h | h | h | h | h | h | h | h
    all_goals first | exact unboxSupported_empty ctx decl h | cases h; simp_all
  · cases h; simp_all

theorem excludedReuse {ctx : Fir.Wasm.Context} {facts : ReuseCapacityFacts}
    (op : decl.value = .unbox id) : ¬ ReuseBudgetedDirectSupported ctx facts decl := by
  simp only [ReuseBudgetedDirectSupported, ReuseConstructorBoxSupported,
    ReuseReadOnlyConstructorSupported, ReuseReadOnlySupported, ReuseAliasSupported]
  rintro ((((((h | h) | h | h | h | h) | h | h) | h) | h) | h | h)
  all_goals first | exact unboxSupported_empty ctx decl h | cases h; simp_all


/-- No price, environment, operand type or compiler context can supply
the structured current-step admission for an unbox. -/
theorem excludedStep {ctx sym impl result facts runtime env cost tail}
    (op : decl.value = .unbox id) :
    ¬ ConcreteStructuredCodeStepAdmission ctx sym impl result facts runtime env cost
      (.let decl tail) := by
  intro step
  cases step with
  | directLet supported => exact excludedReuse op supported
  | pureExternal supported =>
    rcases supported with h | h | h <;> cases h <;> simp_all
  | directCall site => cases op.symm.trans site.valueEq
  | saturatedCall site => cases op.symm.trans site.valueEq
  | lazyHit call => cases call; simp_all
  | lazyMiss call =>
    cases call with
    | intro call _ => cases call; simp_all
  | _ => rename_i h; cases h

end FirBlueprint.Targets.UnifiedFragment.UnboxFrame
