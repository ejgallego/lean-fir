import FirBlueprint.Targets.OriginLetCall
import FirBlueprint.Targets.OriginPrimitive
import FirBlueprint.Targets.OriginReuse
import FirBlueprint.Targets.OriginReset

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Successful let evaluation preserves the origin of every live closure.
A PAP must use a covered name. Other value forms either preserve the
heap, update existing cells, or allocate a non-closure object. -/
theorem evalLet_origin_heap {s : MachineState} {names : Array Name}
    {decl : LCNF.LetDecl .impure} {rt : RuntimeState} {action : LetAction}
    (valid : ClosureHeap (ClosureOrigin s.program names) s.runtime.heap)
    (covered : LetOrigin s.program names decl.value)
    (eval : evalLetValue s decl = .ok (rt, action)) :
    ClosureHeap (ClosureOrigin s.program names) rt.heap := by
  cases h : decl.value with
  | pap fn args =>
    rw [h] at covered
    exact evalLet_origin_pap h covered valid eval
  | proj _ _ _ h | const _ _ _ h => nomatch h
  | lit lit =>
    simp only [evalLetValue, h, pure, Except.pure] at eval
    cases eval
    exact valid.literalSafe lit
  | _ =>
    simp only [evalLetValue, h, Bind.bind, Except.bind, pure, Except.pure] at eval
    repeat' first | contradiction | split at eval
    all_goals
      cases eval
      first
      | exact valid
      | exact valid.ctorSafe (by assumption)
      | exact valid.boxSafe (by assumption)
      | exact valid.resetSafe (by assumption)
      | exact valid.reuseSafe (by assumption)

/-- The caller's continuation and joins are saved together for both
forms of invocation. A direct named call carries its own arity guard. -/
theorem letStep_origin {p : ImpureProgram} {names : Array Name} {s : MachineState}
    {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    (valid : StateOrigin p names s) (control : s.control = .code (.let decl k)) :
    ResultOrigin p names (coreStep s) := by
  obtain rfl := valid.program
  have pair := valid.control
  rw [control, ControlOrigin, CodeOrigin] at pair
  have saved : ∀ frame ∈ Frame.bind decl.fvarId k s.env s.joins :: s.frames,
      FrameOrigin s.program names frame := by
    intro frame mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨pair.2, valid.joins⟩
    · exact valid.frames frame old
  simp only [coreStep, control]
  cases eval : evalLetValue s decl with
  | error _ => trivial
  | ok pair' =>
    obtain ⟨rt, action⟩ := pair'
    have heap := evalLet_origin_heap valid.heap pair.1 eval
    cases action with
    | value _ => exact ⟨rfl, heap, pair.2, valid.joins, valid.frames⟩
    | invokeName fn args =>
      exact ⟨rfl, heap, evalLet_origin_call pair.1 eval, valid.joins, saved⟩
    | invokeValue _ _ => exact ⟨rfl, heap, trivial, valid.joins, saved⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
