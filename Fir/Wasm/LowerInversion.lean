import Fir.Wasm.Lower

/-!
# Inversion lemmas for successful code compilation

These lemmas expose the recursive pieces of a successful compiler result so
proof clients can trace emitted instructions back to source constructs.
-/

namespace Fir.Wasm

open Lean.Compiler

/-- A successful let compilation exposes the separately compiled value and
continuation sequences used to build its emitted instruction list. -/
theorem compileCode_let_inv
    {context : Context} {decl : LCNF.LetDecl .impure}
    {continuation : LCNF.Code .impure} {code : List Instruction}
    (ok : compileCode context (.let decl continuation) = .ok code) :
    ∃ value rest,
      compileLetValue context decl = .ok value ∧
      compileCode context continuation = .ok rest ∧
      code = value ++ [.localSet decl.fvarId] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases valueResult : compileLetValue context decl with
  | error error =>
      simp [liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont,
        ExceptT.mk, valueResult] at core
      cases core
  | ok value =>
      cases restResult : compileCodeCore context continuation with
      | none =>
          simp [liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont,
            ExceptT.mk, valueResult, restResult] at core
      | some result =>
          cases result with
          | error error =>
              simp [liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont,
                ExceptT.mk, valueResult, restResult] at core
              cases core
          | ok rest =>
              simp [liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont,
                ExceptT.mk, valueResult, restResult] at core
              simp only [pure, ExceptT.pure] at core
              simp only [ExceptT.mk] at core
              change (some (.ok (value ++ .localSet decl.fvarId :: rest)) :
                Option (Except CompileError (List Instruction))) = some (.ok code) at core
              have codeEq : value ++ .localSet decl.fvarId :: rest = code :=
                Except.ok.inj (Option.some.inj core)
              refine ⟨value, rest, rfl,
                finishCompileResult_eq_ok_iff.mpr restResult, ?_⟩
              simpa [List.append_assoc] using codeEq.symm

/-- The persistent increment compiles to exactly the continuation, including
when that continuation fails to compile. -/
theorem compileCode_inc_persistent_eq {context : Context} {objectId : Lean.FVarId}
    {amount : Nat} {check : Bool} {k : LCNF.Code .impure} :
    compileCode context (.inc objectId amount check true k) =
      compileCode context k := by
  unfold compileCode
  rw [compileCodeCore.eq_def]
  simp only
  cases compileCodeCore context k with
  | none => rfl
  | some result => cases result <;> rfl

/-- The persistent decrement compiles to exactly the continuation, including
when that continuation fails to compile. -/
theorem compileCode_dec_persistent_eq {context : Context} {objectId : Lean.FVarId}
    {amount : Nat} {check : Bool} {fields : Option Nat} {k : LCNF.Code .impure} :
    compileCode context (.dec objectId amount check true fields k) =
      compileCode context k := by
  unfold compileCode
  rw [compileCodeCore.eq_def]
  simp only
  cases compileCodeCore context k with
  | none => rfl
  | some result => cases result <;> rfl

end Fir.Wasm
