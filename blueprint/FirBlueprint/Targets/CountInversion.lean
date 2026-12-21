import Fir.Wasm.Lower

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {ctx : Context} {id : FVarId} {amount : Nat} {check persistent : Bool}
  {k : LCNF.Code .impure} {tape : List Instruction}

/-- Both count operations compile the continuation first. A persistent
operation needs no local. Otherwise successful compilation determines
the read instruction and the existence of the local. -/
private theorem count_invert (op : RuntimeOp)
    (core : (do
      let rest ← compileCodeCore ctx k
      if persistent then return rest
      let (object, _) ← liftCompileResult (getLocal ctx id)
      return [object, .call (.runtime op)] ++ rest : CompileM _) = some (.ok tape)) :
    ∃ rest, compileCode ctx k = .ok rest ∧
      if persistent then tape = rest else ∃ kind,
        getLocal ctx id = .ok (.localGet id, kind) ∧
        tape = [.localGet id, .call (.runtime op)] ++ rest := by
  cases tail : compileCodeCore ctx k with
  | none => rw [tail] at core; cases core
  | some r =>
    rw [tail] at core
    cases r with
    | error => cases core
    | ok xs =>
      refine ⟨xs, finishCompileResult_eq_ok_iff.mpr tail, ?_⟩
      cases persistent with
      | true => cases core; rfl
      | false =>
        unfold getLocal at core ⊢
        cases lookup : findLocalKind? ctx.localKinds id with
        | none => rw [lookup] at core; cases core
        | some kind =>
          rw [lookup] at core
          cases core
          exact ⟨kind, rfl, rfl⟩

/-- Invert the actual increment including its amount and check flag. -/
theorem compileCode_inc_invert
    (compiled : compileCode ctx (.inc id amount check persistent k) = .ok tape) :
    ∃ rest, compileCode ctx k = .ok rest ∧
      if persistent then tape = rest else ∃ kind,
        getLocal ctx id = .ok (.localGet id, kind) ∧
        tape = [.localGet id, .call (.runtime (.inc amount check))] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp compiled
  rw [compileCodeCore.eq_def] at core
  exact count_invert (.inc amount check) core

/-- A decrement also preserves the optional number of object fields. -/
theorem compileCode_dec_invert {fields : Option Nat}
    (compiled : compileCode ctx (.dec id amount check persistent fields k) = .ok tape) :
    ∃ rest, compileCode ctx k = .ok rest ∧
      if persistent then tape = rest else ∃ kind,
        getLocal ctx id = .ok (.localGet id, kind) ∧
        tape = [.localGet id, .call (.runtime (.dec amount check fields))] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp compiled
  rw [compileCodeCore.eq_def] at core
  exact count_invert (.dec amount check fields) core

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
