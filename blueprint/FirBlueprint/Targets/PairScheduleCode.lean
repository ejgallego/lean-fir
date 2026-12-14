import FirBlueprint.Targets.PairProgram
import Fir.Wasm.Lower

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

/-- Lowering an arbitrary `rcPrefix c steps k` emits `countCode steps ++ tape`
whenever `c` resolves to a `tobject` local and `k` compiles to `tape`.
`compileCode` imposes no bounds on `inc`/`dec` counts. -/
theorem compileCode_rcPrefix
    (ctx : Context) (steps : List (Bool × Nat)) (k : LCNF.Code .impure)
    (tape : List Instruction)
    (hc : getLocal ctx c = .ok (.localGet c, .tobject))
    (hk : compileCode ctx k = .ok tape) :
    compileCode ctx (rcPrefix c steps k) = .ok (countCode steps ++ tape) := by
  induction steps with
  | nil =>
      simpa [rcPrefix, countCode] using hk
  | cons step rest ih =>
      rcases step with ⟨isInc, n⟩
      cases isInc with
      | true =>
          change compileCode ctx (.inc c n true false (rcPrefix c rest k)) =
            .ok (([.localGet c, .call (.runtime (.inc n true))] ++ countCode rest) ++ tape)
          rw [compileCode_inc hc ih, List.append_assoc]
      | false =>
          change compileCode ctx (.dec c n true false none (rcPrefix c rest k)) =
            .ok (([.localGet c, .call (.runtime (.dec n true none))] ++ countCode rest) ++ tape)
          rw [compileCode_dec hc ih, List.append_assoc]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
