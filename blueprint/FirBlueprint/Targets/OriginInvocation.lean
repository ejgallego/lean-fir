import FirBlueprint.Targets.OriginConsume
import FirBlueprint.Targets.OriginInvoke

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {p : ImpureProgram} {names : Array Name} {s : MachineState}

/-- A successful closure lookup supplies the target name before
consumption, even if the operation releases the last reference. -/
theorem invokeClosure_origin (valid : StateOrigin p names s)
    (program : ProgramOrigin p names) (function : Value) (args : Array Value) :
    ResultOrigin p names (invokeClosure s function args) := by
  cases function with
  | object ref =>
    cases ref with
    | tagged _ => trivial
    | heap l =>
      simp only [invokeClosure]
      cases take : takeClosureApplication s.runtime l with
      | error _ => trivial
      | ok result =>
        obtain ⟨after, fn, arity, fixed⟩ := result
        obtain ⟨⟨allowed, _⟩, heap⟩ := valid.heap.takeSafe take
        exact invokeDecl_origin
          (s := { s with runtime := after })
          ⟨valid.program, heap, valid.control, valid.joins, valid.frames⟩
          program (fun _ _ _ => allowed)
  | _ => trivial

/-- A named invocation either reads a cached value or enters the named
declaration. The name condition matters only for too few arguments. -/
theorem invokeName_origin {fn : Name} {args : Array Value}
    (valid : StateOrigin p names s) (program : ProgramOrigin p names)
    (control : s.control = .invokeName fn args) :
    ResultOrigin p names (coreStep s) := by
  have entry := valid.control
  rw [control] at entry
  have invoke := invokeDecl_origin valid program (fn := fn) (args := args) entry
  simp only [coreStep, control]
  split
  · split
    · exact ⟨valid.program, valid.heap, trivial, valid.joins, valid.frames⟩
    · exact invoke
  · exact invoke

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
