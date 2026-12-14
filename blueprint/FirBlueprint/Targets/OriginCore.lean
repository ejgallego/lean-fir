import FirBlueprint.Targets.OriginInvocation
import FirBlueprint.Targets.OriginLetHeap
import FirBlueprint.Targets.OriginYield
import FirBlueprint.Targets.OriginBranches
import FirBlueprint.Targets.OriginConstructor

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {p : ImpureProgram} {names : Array Name} {s : MachineState}

/-- One interpreter inspection preserves the origin invariant. On an
external call this establishes it for the waiting configuration only. -/
theorem coreStep_origin (program : ProgramOrigin p names)
    (valid : StateOrigin p names s) : ResultOrigin p names (coreStep s) := by
  cases control : s.control with
  | yielded v => exact yielded_origin valid control
  | invokeName fn args => exact invokeName_origin valid program control
  | invokeValue function args =>
    simpa only [coreStep, control] using invokeClosure_origin valid program function args
  | code code =>
    have covered := valid.control
    rw [control, ControlOrigin] at covered
    cases code with
    | «let» decl k => exact letStep_origin valid control
    | «fun» _ _ h => nomatch h
    | jp decl k =>
      rw [CodeOrigin] at covered
      simp only [coreStep, control]
      refine ⟨valid.program, valid.heap, covered.2, ?_, valid.frames⟩
      intro entry mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact covered.1
      · exact valid.joins entry old
    | jmp id args =>
      simp only [coreStep, control]
      split
      · trivial
      · rename_i decl found
        split
        · trivial
        · split
          · trivial
          · exact ⟨valid.program, valid.heap, findJoin_origin valid.joins found,
              valid.joins, valid.frames⟩
    | cases cs =>
      rw [CodeOrigin] at covered
      simp only [coreStep, control]
      split
      · trivial
      · split
        · trivial
        · split
          · rename_i body found
            have branch := chooseAlt_origin (fun a h => covered a (Array.mem_def.mpr h)) found
            exact ⟨valid.program, valid.heap, branch, valid.joins, valid.frames⟩
          · trivial
    | «return» _ =>
      simp only [coreStep, control]
      split
      · exact ⟨valid.program, valid.heap, trivial, valid.joins, valid.frames⟩
      · trivial
    | unreach _ => simp only [coreStep, control]; trivial
    | _ =>
      rw [CodeOrigin] at covered
      simp only [coreStep, control]
      repeat' first | trivial | split
      all_goals
        refine ⟨valid.program, ?_, covered, valid.joins, valid.frames⟩
        first
        | exact valid.heap
        | exact valid.heap.osetSafe (by assumption)
        | exact valid.heap.usetSafe (by assumption)
        | exact valid.heap.ssetSafe (by assumption)
        | exact valid.heap.setTagSafe (by assumption)
        | exact valid.heap.incSafe (by assumption)
        | exact valid.heap.decSafe (by assumption)
        | exact valid.heap.deleteSafe (by assumption)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
