import FirBlueprint.Targets.CallInvokeInversion
import FirBlueprint.Targets.CallEnterExcess

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Entering code without growing the frame stack rules out both a
short call and a call that must reapply an excess argument suffix. -/
theorem invokeDecl_saturated_invert
    {s t : MachineState} {fn : Name} {args : Array Value} {body : LCNF.Code .impure}
    (call : invokeDecl s fn args = .next t)
    (entered : t.control = .code body)
    (same : t.frames = s.frames) :
    ∃ target, s.program.findDecl? fn = some target ∧ target.value = .code body ∧
      args.size = target.params.size ∧ bindParams target.params args = .ok t.env ∧
      t.runtime = s.runtime := by
  obtain ⟨target, found, value, lower, bound, runtime⟩ := invokeDecl_code_invert call entered
  have eq : args.size = target.params.size := by
    refine Nat.le_antisymm ?_ lower
    apply Nat.le_of_not_gt
    intro over
    obtain ⟨_, _, _, excess⟩ := invokeDecl_excess found value over
    have different := congrArg MachineState.frames (CoreResult.next.inj (call.symm.trans excess))
    have impossible := congrArg List.length (same.symm.trans different)
    simp at impossible
  refine ⟨target, found, value, eq, ?_, runtime⟩
  simpa [← eq] using bound

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
