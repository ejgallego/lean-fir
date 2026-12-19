import Fir.LeanIR.Interpreter

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A successful `.invokeValue` core step must unbox a heap closure
and delegate to `invokeDecl` with its captured arguments prepended. -/
theorem closure_invoke_invert
    {s t : MachineState} {v : Value} {vs : Array Value}
    (control : s.control = .invokeValue v vs)
    (step : coreStep s = .next t) :
    ∃ location consumed fn arity fixed,
      v = .object (.heap location) ∧
      takeClosureApplication s.runtime location = .ok (consumed, fn, arity, fixed) ∧
      invokeDecl { s with runtime := consumed } fn (fixed ++ vs) = .next t := by
  unfold coreStep at step
  rw [control] at step
  dsimp only [invokeClosure] at step
  cases v with
  | object ref =>
      cases ref with
      | heap location =>
          dsimp only at step
          cases hTake : takeClosureApplication s.runtime location with
          | error fault =>
              rw [hTake] at step
              simp [fail] at step
          | ok res =>
              rcases res with ⟨consumed, fn, arity, fixed⟩
              rw [hTake] at step
              exact ⟨location, consumed, fn, arity, fixed, rfl, hTake, step⟩
      | _ =>
          simp [fail] at step
  | _ =>
      simp [fail] at step

/-- Every `invokeDecl` step landing in `.code body` must have resolved `fn` to a
code declaration with enough arguments and bound the prefix of arguments to
`t.env` (ruling out under-saturated closure allocation and externals without any
saturation hypothesis). -/
theorem invokeDecl_code_invert
    {s t : MachineState} {fn : Name} {args : Array Value} {body : LCNF.Code .impure}
    (invoke : invokeDecl s fn args = .next t)
    (nextControl : t.control = .code body) :
    ∃ target,
      s.program.findDecl? fn = some target ∧
      target.value = .code body ∧
      target.params.size ≤ args.size ∧
      bindParams target.params (args.extract 0 target.params.size) = .ok t.env ∧
      t.runtime = s.runtime := by
  unfold invokeDecl at invoke
  cases hFind : s.program.findDecl? fn with
  | none =>
      rw [hFind] at invoke
      simp [fail] at invoke
  | some target =>
      rw [hFind] at invoke
      dsimp only at invoke
      by_cases hLt : args.size < target.params.size
      · simp only [hLt, ↓reduceIte] at invoke
        cases invoke
        simp [MachineState.withValue] at nextControl
      · have hGe : target.params.size ≤ args.size := Nat.le_of_not_lt hLt
        simp only [hLt, ↓reduceIte] at invoke
        cases hBind : bindParams target.params (args.extract 0 target.params.size) with
        | error fault =>
            rw [hBind] at invoke
            simp [fail] at invoke
        | ok env =>
            rw [hBind] at invoke
            dsimp only at invoke
            cases hVal : target.value with
            | extern ext =>
                rw [hVal] at invoke
                simp at invoke
            | code code =>
                rw [hVal] at invoke
                dsimp only at invoke
                cases invoke
                cases nextControl
                exact ⟨target, rfl, hVal, hGe, hBind, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
