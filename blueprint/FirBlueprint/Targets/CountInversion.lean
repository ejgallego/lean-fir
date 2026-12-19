import Fir.Wasm.Lower

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A compiled increment contains a compiled continuation. A persistent
increment emits nothing. Otherwise recover the actual local and the
runtime call, including the amount and check flag. -/
theorem compileCode_inc_invert
    {ctx : Context} {id : FVarId} {amount : Nat} {check persistent : Bool}
    {k : LCNF.Code .impure} {tape : List Instruction}
    (compiled : compileCode ctx (.inc id amount check persistent k) = .ok tape) :
    ∃ rest, compileCode ctx k = .ok rest ∧
      if persistent then tape = rest else ∃ ins kind,
        getLocal ctx id = .ok (ins, kind) ∧
        tape = [ins, .call (.runtime (.inc amount check))] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp compiled
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases tail : compileCodeCore ctx k with
  | none => rw [tail] at core; cases core
  | some r =>
    rw [tail] at core
    cases r with
    | error => cases core
    | ok xs =>
      have ok := finishCompileResult_eq_ok_iff.mpr tail
      refine ⟨xs, ok, ?_⟩
      cases persistent with
      | true => exact Except.ok.inj (compiled.symm.trans (compileCode_inc_persistent ok))
      | false =>
        cases localCode : getLocal ctx id with
        | error => rw [localCode] at core; cases core
        | ok pair =>
          exact ⟨pair.1, pair.2, rfl, Except.ok.inj (compiled.symm.trans (compileCode_inc localCode ok))⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
