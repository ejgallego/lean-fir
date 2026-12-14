import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteCompilerCorrectness

/-! No partial-application `let` binding is admitted by
`ReuseBudgetedDirectSupported`: every direct subfamily fixes `decl.value` to a
non-PAP constructor. In particular, the pair program's opening `capture`
binding (`decl.value = .pap \`project #[.fvar u]`) falls outside the direct
admission family. -/

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- No partial-application `let` binding belongs to `ReuseBudgetedDirectSupported`:
every direct subfamily fixes `decl.value` to a non-PAP form. -/
theorem pap_not_reuseBudgetedDirectSupported
    {ctx : Fir.Wasm.Context} {facts : ReuseCapacityFacts}
    {decl : LCNF.LetDecl .impure} {fn : Name} {args : Array (LCNF.Arg .impure)}
    (hPap : decl.value = .pap fn args) :
    ¬ ReuseBudgetedDirectSupported ctx facts decl := by
  intro h
  simp only [ReuseBudgetedDirectSupported, ReuseConstructorBoxSupported,
    ReuseReadOnlyConstructorSupported, ReuseReadOnlySupported, ReuseAliasSupported] at h
  rcases h with ((((((h | h) | h | h | h | h) | h | h) | h) | h) | h | h)
  all_goals cases h; simp_all

/-- The pair program's partial application `capture` is not admitted by
`ReuseBudgetedDirectSupported` in `q.callerContext` for any reuse-capacity
fact row. -/
theorem capture_not_reuseBudgetedDirectSupported (q : Invocation)
    (facts : ReuseCapacityFacts) :
    ¬ ReuseBudgetedDirectSupported q.callerContext facts capture :=
  pap_not_reuseBudgetedDirectSupported rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
