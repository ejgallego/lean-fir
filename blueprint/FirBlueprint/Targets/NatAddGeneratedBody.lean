import FirBlueprint.Targets.NatAddGeneratedCall

/-!
# Instructions of the actual captured Nat-add body

Successful production compilation determines the instruction syntax without
assuming a canonical ABI equation or either operand's erasure classification.
-/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets

/-- The symbolic body selected by the captured binary call and its return. -/
noncomputable def natAddSymbolicBody : List Instruction :=
  [.localGet natAddLeftParameter.fvarId,
    .localGet natAddRightParameter.fvarId,
    .call (.declaration ``Nat.add),
    .localSet natAddCall.fvarId,
    .localGet natAddCall.fvarId, .ret]

/-- Invert successful compilation of a let immediately returning its result. -/
private theorem letReturnInstructionsOfCompileCode
    (context : Context) (decl : LCNF.LetDecl .impure)
    {instructions : List Instruction}
    (compiled : compileCode context (.let decl (.return decl.fvarId)) =
      .ok instructions) :
    ∃ valueInstructions,
      compileLetValue context decl = .ok valueInstructions ∧
      instructions = valueInstructions ++
        [.localSet decl.fvarId, .localGet decl.fvarId, .ret] := by
  have core := finishCompileResult_eq_ok_iff.mp compiled
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases valueResult : compileLetValue context decl with
  | error error =>
      rw [valueResult] at core
      change some (Except.error error) = some (Except.ok instructions) at core
      cases Option.some.inj core
  | ok valueInstructions =>
      rw [valueResult] at core
      rw [compileCodeCore.eq_def] at core
      simp only at core
      cases found : findLocalKind? context.localKinds decl.fvarId with
      | none =>
          have localError : getLocal context decl.fvarId =
              .error (.unknownVariable decl.fvarId) := by
            simp only [getLocal, found]
          rw [localError] at core
          change some (Except.error (CompileError.unknownVariable decl.fvarId)) =
            some (Except.ok instructions) at core
          cases Option.some.inj core
      | some kind =>
          have localCompiled : getLocal context decl.fvarId =
              .ok (.localGet decl.fvarId, kind) := by
            simp only [getLocal, found]
          rw [localCompiled] at core
          change some (Except.ok (valueInstructions ++ [.localSet decl.fvarId] ++
            [.localGet decl.fvarId, .ret])) = some (Except.ok instructions) at core
          have result := Except.ok.inj (Option.some.inj core)
          refine ⟨valueInstructions, rfl, ?_⟩
          simpa only [List.append_assoc, List.singleton_append] using result.symm

/-- Successful production compilation fixes the actual captured body's six
instructions; no ABI classification or operand-retention premise is supplied. -/
theorem natAddBodyOfCompileCode
    (context : Context) (program : context.program = natAddProgram)
    {instructions : List Instruction}
    (compiled : compileCode context
      (.let natAddCall (.return natAddCall.fvarId)) = .ok instructions) :
    instructions = natAddSymbolicBody := by
  obtain ⟨valueInstructions, valueCompiled, body⟩ :=
    letReturnInstructionsOfCompileCode context natAddCall compiled
  have call := natAddCallInstructionsOfCompileLetValue context program valueCompiled
  simpa only [natAddSymbolicBody, call, List.cons_append, List.nil_append] using body

end FirBlueprint.Targets
