import FirBlueprint.Targets.PapLiftCallee
import FirBlueprint.Targets.ObjectPhysicalErasure

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

private theorem physical_imports_length :
    (s.physical s.symbolic).imports.length = s.symbolic.imports.size := by
  simp [physical]

/-- Calling the internal projection callee at `s.symbolic.imports.size` in
`s.physical s.symbolic` with positive fuel returns the second argument on top
of the caller tail without modifying the store or consulting the host
environment. -/
theorem callee_run (f : Nat) (x b : Wasm.Value) (tail : List Wasm.Value)
    (st : Wasm.Store Host) (env : Wasm.HostEnv Host) :
    Wasm.run (f + 1) (s.physical s.symbolic) s.symbolic.imports.size st (b :: x :: tail) env =
      .Success (b :: tail) st := by
  exact PapTargets.module_project_callee_run _ false _ f s.physical_imports_length rfl x b tail st env

/-- Calling the internal projection callee at `s.symbolic.imports.size` in
`s.physical s.symbolic` with zero fuel runs out of fuel for any operand stack,
store, and host environment. -/
theorem callee_run_zero (stack : List Wasm.Value)
    (st : Wasm.Store Host) (env : Wasm.HostEnv Host) :
    Wasm.run 0 (s.physical s.symbolic) s.symbolic.imports.size st stack env = .OutOfFuel := by
  exact PapTargets.module_project_callee_run_zero _ false _ s.physical_imports_length rfl stack st env

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
