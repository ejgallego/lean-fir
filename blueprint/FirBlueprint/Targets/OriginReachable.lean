import FirBlueprint.Targets.OriginCore
import FirBlueprint.Targets.OriginPaths
import FirBlueprint.Targets.OriginExternal
import FirBlueprint.Targets.OriginCandidate

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The host may move closures or change their ownership metadata.
Every live closure payload it returns must already have been live.
No condition here constrains allocations of other object kinds. -/
def NoClosureInjection : ExternalSpec :=
  fun _ before response => ∀ l c fn arity fixed,
    findCell? response.heap l = some c → c.live = true →
    c.object = .closure fn arity fixed →
    ∃ oldLoc oldCell, findCell? before.heap oldLoc = some oldCell ∧
      oldCell.live = true ∧ oldCell.object = .closure fn arity fixed

variable {p : ImpureProgram} {names : Array Name} {s t : MachineState}
  {rt : RuntimeState} {entry : Name} {args : Array Value} {n : Nat}

/-- Starting with a heap containing no live closures and enough
arguments for the entry declaration establishes the invariant. -/
theorem initial_origin
    (empty : ∀ l c fn arity fixed, findCell? rt.heap l = some c →
      c.live = true → c.object ≠ .closure fn arity fixed)
    (arity : ∀ d, p.findDecl? entry = some d → d.params.size ≤ args.size) :
    StateOrigin p names (initialState p entry args rt) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro l c fn arity fixed found live obj
    exact (empty l c fn arity fixed found live obj).elim
  · exact fun d found lt => (Nat.not_lt_of_ge (arity d found) lt).elim
  · intro j mem
    cases mem
  · intro f mem
    cases mem

/-- All finite relational paths preserve origin under static code
coverage and the host's restriction on returned closures. -/
theorem origin_along_steps {spec : ExternalSpec}
    (program : ProgramOrigin p names)
    (external : ∀ req before response, spec req before response →
      NoClosureInjection req before response)
    (valid : StateOrigin p names s)
    (steps : Steps spec n s t) :
    StateOrigin p names t :=
  steps_origin valid (fun _ => coreStep_origin program)
    (fun req _ response state ok =>
      resume_origin_noInjection state (external req _ response ok)) steps

/-- A successful prefix of the executable interpreter determines a
declaration in the selected table for each live closure. No separate
membership certificate is needed at the reached location. -/
theorem reachable_closure_candidate
    {context : Fir.Wasm.Context} {impl : ExternalImpl} {location : Location}
    {cell : HeapCell} {fn : Name} {arity : Nat} {fixed : Array Value}
    (program : ProgramOrigin context.program names)
    (candidates : context.closureCandidates? = none ∨
      context.closureCandidates? =
        some (context.program.decls.filter fun d => names.contains d.name))
    (external : impl.Implements NoClosureInjection)
    (empty : ∀ l c f a vs, findCell? rt.heap l = some c →
      c.live = true → c.object ≠ .closure f a vs)
    (saturated : ∀ d, context.program.findDecl? entry = some d → d.params.size ≤ args.size)
    (path : ExecSteps impl n (initialState context.program entry args rt) t)
    (found : findCell? t.runtime.heap location = some cell)
    (live : cell.live = true)
    (obj : cell.object = .closure fn arity fixed) :
    ∃ target, context.program.findDecl? fn = some target ∧
      arity = target.params.size ∧ fixed.size < arity ∧
      target ∈ (context.closureCandidates?.getD context.program.decls).toList := by
  have reached := execSteps_origin external (initial_origin empty saturated)
    (fun _ => coreStep_origin program)
    (fun _ _ _ state ok => resume_origin_noInjection state ok) path
  exact closureOrigin_candidate_of_optional reached.heap found live obj candidates

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
