import Fir.Wasm.Lower

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Invert successful lowering of a partial-application `let` declaration
without restricting `decl.binderName`. -/
theorem papCompile_invert
    {context : Context} {decl : LCNF.LetDecl .impure}
    {fn : Name} {args : Array (LCNF.Arg .impure)}
    {source : List Instruction}
    (valueEq : decl.value = .pap fn args)
    (compiled : compileLetValue context decl = .ok source) :
    ∃ target kind code fields,
      context.program.findDecl? fn = some target ∧
      checkedAbiKind decl.type = .ok kind ∧
      args.size < target.params.size ∧
      compilePartialArguments context target args = .ok (code, fields) ∧
      source = code ++ [.call (.runtime (.partialApply fn target.params.size args.size fields kind))] := by
  simp only [compileLetValue, letValueKind, valueEq, Bind.bind, Except.bind,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at compiled
  cases kindEq : checkedAbiKind decl.type with
  | error _ =>
      rw [kindEq] at compiled
      cases compiled
  | ok kind =>
      rw [kindEq] at compiled
      cases targetEq : context.program.findDecl? fn with
      | none =>
          rw [targetEq] at compiled
          cases compiled
      | some target =>
          rw [targetEq] at compiled
          by_cases tooMany : args.size ≥ target.params.size
          · simp only [tooMany, ↓reduceIte] at compiled
            cases compiled
          · have fixedLt : args.size < target.params.size := Nat.lt_of_not_ge tooMany
            simp only [tooMany, ↓reduceIte] at compiled
            cases partialEq : compilePartialArguments context target args with
            | error _ =>
                rw [partialEq] at compiled
                cases compiled
            | ok pair =>
                rcases pair with ⟨code, fields⟩
                rw [partialEq] at compiled
                cases compiled
                exact ⟨target, kind, code, fields, rfl, rfl, fixedLt, partialEq, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
