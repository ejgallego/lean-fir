import FirBlueprint.Targets.NatAddSupported

/-!
Successful compilation determines the actual captured Nat-add call's output.
The proof does not assume canonical type classification or parameter retention:
the call's successful value-kind check already excludes a void annotation.
-/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets

private theorem checkedAbiKind?_of_valueKind (type : Expr) {kind : AbiKind}
    (checked : checkedAbiKind type = .ok kind) :
    checkedAbiKind? type = .ok (some kind) := by
  cases classified : abiKind? type with
  | error error =>
      simp [checkedAbiKind, abiKind, classified, Bind.bind, Except.bind] at checked
  | ok selected =>
      cases selected with
      | none =>
          simp [checkedAbiKind, abiKind, classified,
            Bind.bind, Except.bind, pure, Except.pure] at checked
      | some actual =>
          simp [checkedAbiKind, abiKind, classified,
            Bind.bind, Except.bind, pure, Except.pure] at checked
          subst actual
          simp [checkedAbiKind?, classified, pure, Except.pure]

private theorem natAddArgumentInstructionsOfCompile
    (context : Context) (program : context.program = natAddProgram)
    {kind : AbiKind}
    (classified : checkedAbiKind? LCNF.ImpureType.tobject = .ok (some kind))
    {arguments : List Instruction} {kinds : Array AbiKind}
    (compiled : compileDeclarationArguments context natAddExternalDeclaration
      #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId] =
        .ok (arguments, kinds)) :
    arguments = [.localGet natAddLeftParameter.fvarId,
      .localGet natAddRightParameter.fvarId] := by
  obtain ⟨_, _, _, _, params, _, _, _, _, leftType, rightType⟩ :=
    natAddCaptureSignatures
  cases left : findLocalKind? context.localKinds natAddLeftParameter.fvarId <;>
    cases right : findLocalKind? context.localKinds natAddRightParameter.fvarId <;>
    simp [compileDeclarationArguments, params, checkedDeclarationParamKind,
      program, leftType, rightType, classified,
      natAddExternalParameterRetention.1, natAddExternalParameterRetention.2,
      compileDeclarationArgument, compileArg, left, right,
      Bind.bind, Except.bind, pure, Except.pure] at compiled
  all_goals split_ifs at compiled
  all_goals simp_all

/-- Every successful compilation of the actual captured call reads its two
arguments in order and calls the named external. Compiler guards may fail,
but no successful guard choice changes these instructions. -/
theorem natAddCallInstructionsOfCompileLetValue
    (context : Context) (program : context.program = natAddProgram)
    {instructions : List Instruction}
    (compiled : compileLetValue context natAddCall = .ok instructions) :
    instructions = [.localGet natAddLeftParameter.fvarId,
      .localGet natAddRightParameter.fvarId, .call (.declaration ``Nat.add)] := by
  cases result : letValueKind natAddCall with
  | error error => simp [compileLetValue, result, Bind.bind, Except.bind] at compiled
  | ok kind =>
      have checked : checkedAbiKind LCNF.ImpureType.tobject = .ok kind := by
        simpa only [letValueKind, natAddCaptureBody.2.1, natAddCaptureBody.2.2.1] using result
      have classified := checkedAbiKind?_of_valueKind _ checked
      cases arguments : compileDeclarationArguments context natAddExternalDeclaration
          #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId] with
      | error error =>
          simp [compileLetValue, result, natAddCaptureBody.2.1, program,
            natAddExternalLookup, arguments, Bind.bind, Except.bind] at compiled
      | ok pair =>
          obtain ⟨argumentCode, argumentKinds⟩ := pair
          have argumentShape := natAddArgumentInstructionsOfCompile context program
            classified arguments
          simpa [compileLetValue, result, natAddCaptureBody.2.1, program,
            natAddExternalLookup, arguments, argumentShape,
            Bind.bind, Except.bind, pure, Except.pure,
            Functor.map, Except.map] using compiled.symm

end FirBlueprint.Targets
