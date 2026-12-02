import FirBlueprint.Contracts.ReuseFragment
import FirTalos.ConcreteSourceValidation

/-! The retained-capacity boundary of production supported lowering. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete (validateSupported_of_lowerSupported validateSupported_facts)

namespace FirBlueprint.Targets.ReuseFragment

/-- Reset propagates an existing capacity fact. In an empty fact map its
result binder still has no evidence, even when the operand is a parameter. -/
theorem resetFromEmptyCapacityFacts
    (binder : LCNF.LetDecl .impure) (id : FVarId) (count : Nat)
    (value : binder.value = .reset count id) :
    reuseCapacityLetFacts? [] binder = some [] := by
  simp [reuseCapacityLetFacts?, value, findReuseCapacityEvidence?, eraseReuseCapacityFact]

/-- Reuse requires a recorded capacity bound for its token. -/
theorem untrackedReuseRejected
    {facts : ReuseCapacityFacts} {binder : LCNF.LetDecl .impure}
    {token : FVarId} {info : LCNF.CtorInfo} {updateHeader : Bool}
    {args : Array (LCNF.Arg .impure)} {tail : LCNF.Code .impure}
    (value : binder.value = .reuse token info updateHeader args)
    (untracked : findReuseCapacityEvidence? facts token = none) :
    reuseCapacitySafeCode facts (.let binder tail) = false := by
  simp [reuseCapacitySafeCode, reuseCapacityLetFacts?, value,
    findFittingReuseCapacityEvidence?, untracked, Bind.bind, Option.bind]

/-- A failing body check prevents lowering of the entire declaration group. -/
theorem noLoweringOfUnsafeReuse
    {program : ImpureProgram} {decl : LCNF.Decl .impure} {body : LCNF.Code .impure}
    (member : decl ∈ program.decls) (code : decl.value = .code body)
    (unsafeReuse : reuseCapacitySafeCode [] body = false) :
    ¬ ∃ symbolic, lowerSupported program = .ok symbolic := by
  rintro ⟨symbolic, lowered⟩
  have safe := (validateSupported_facts (validateSupported_of_lowerSupported lowered)).2
  have checked := reuseCapacitySafeProgram_code program decl body safe member code
  rw [unsafeReuse] at checked
  cases checked

end FirBlueprint.Targets.ReuseFragment
