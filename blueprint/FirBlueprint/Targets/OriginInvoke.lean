import FirBlueprint.Targets.ClosureControlOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem pushInvokeFrames_origin {p : ImpureProgram} {names : Array Name}
    {frames : List Frame} {fn : Name} {extraArgs : Array Value} {cache : Bool}
    (valid : ∀ frame ∈ frames, FrameOrigin p names frame) :
    ∀ frame ∈
      (let frames := if extraArgs.isEmpty then frames else .apply extraArgs :: frames
       if cache then .cache fn :: frames else frames),
      FrameOrigin p names frame := by
  intro frame mem
  dsimp only at mem
  split at mem
  · simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · trivial
    · split at mem
      · exact valid frame mem
      · simp only [List.mem_cons] at mem
        rcases mem with rfl | mem
        · trivial
        · exact valid frame mem
  · split at mem
    · exact valid frame mem
    · simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · trivial
      · exact valid frame mem

/-- Direct declaration invocation preserves `StateOrigin` across every branch:
missing declaration, underapplied closure allocation, saturated or overapplied
internal code (with optional `apply`/`cache` frames), and external wait. -/
theorem invokeDecl_origin {p : ImpureProgram} {names : Array Name}
    {s : MachineState} {fn : Name} {args : Array Value}
    (valid : StateOrigin p names s)
    (program : ProgramOrigin p names)
    (entry : NamedEntry p names fn args.size) :
    ResultOrigin p names (invokeDecl s fn args) := by
  unfold invokeDecl
  cases found : s.program.findDecl? fn with
  | none =>
    simp [fail, ResultOrigin]
  | some decl =>
    have foundP : p.findDecl? fn = some decl := by
      simpa [valid.program] using found
    simp only
    by_cases under : args.size < decl.params.size
    · simp only [under, ↓reduceIte, MachineState.withValue, ResultOrigin]
      refine
        { program := valid.program
          heap := valid.heap.alloc (.closure fn decl.params.size args) false ?_
          control := trivial
          joins := valid.joins
          frames := valid.frames }
      intro fn' arity fixed eq
      cases eq
      exact ⟨entry decl foundP under, decl, foundP, rfl, under⟩
    · simp only [under, ↓reduceIte]
      cases bound : bindParams decl.params (args.extract 0 decl.params.size) with
      | error fault =>
        simp [fail, ResultOrigin]
      | ok env =>
        simp only
        have hFrames := pushInvokeFrames_origin (fn := fn)
          (extraArgs := args.extract decl.params.size args.size)
          (cache := decl.params.isEmpty && args.isEmpty) valid.frames
        have hJoins : JoinOrigins p names [] := by
          intro j mem
          cases mem
        cases val : decl.value with
        | code body =>
          exact
            { program := valid.program
              heap := valid.heap
              control := program fn decl body foundP val
              joins := hJoins
              frames := hFrames }
        | extern ext =>
          exact
            { program := valid.program
              heap := valid.heap
              control := valid.control
              joins := hJoins
              frames := hFrames }

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
