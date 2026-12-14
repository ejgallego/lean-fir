import FirBlueprint.Targets.OriginPersistent
import FirBlueprint.Targets.ClosureControlOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Stepping a yielded value preserves `StateOrigin` across every frame form:
halting on an empty stack, restoring a saved continuation and its join points,
dispatching an extra-argument `apply` frame, or caching a global value. -/
theorem yielded_origin {p : ImpureProgram} {names : Array Name} {s : MachineState} {v : Value}
    (valid : StateOrigin p names s)
    (control : s.control = .yielded v) :
    ResultOrigin p names (coreStep s) := by
  unfold coreStep
  rw [control]
  dsimp only
  cases hFrames : s.frames with
  | nil =>
      exact trivial
  | cons frame frames =>
      have hFrame : FrameOrigin p names frame :=
        valid.frames frame (by simp [hFrames])
      have hRest : ∀ f ∈ frames, FrameOrigin p names f := fun f hf =>
        valid.frames f (by simp [hFrames, hf])
      cases frame with
      | bind fvarId continuation env joins =>
          exact {
            program := valid.program
            heap := valid.heap
            control := hFrame.1
            joins := hFrame.2
            frames := hRest
          }
      | apply args =>
          exact {
            program := valid.program
            heap := valid.heap
            control := trivial
            joins := valid.joins
            frames := hRest
          }
      | cache name =>
          exact {
            program := valid.program
            heap := valid.heap.cacheSafe name v
            control := trivial
            joins := valid.joins
            frames := hRest
          }

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
