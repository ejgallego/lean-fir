import FirBlueprint.Targets.ObjectEntryRun
import FirBlueprint.Targets.ObjectDispatchCutoff
import FirBlueprint.Targets.ObjectLayoutRun
import FirBlueprint.Targets.ObjectDeadBranch
import FirBlueprint.Targets.ObjectResolvedPath
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

variable (a b : UInt64)

/-- The internal call is inside two tests. The caller, both tests and the
projection body must each receive positive fuel. After the four imports
have been accounted for, the second operand is passed through unchanged. -/
theorem physical_run {env : Wasm.HostEnv Host} {start live final : Wasm.Store Host}
    {addr x : Wasm.Value} (calls : s.Calls a env start live final addr x)
    (value : Wasm.Value) (tail : List Wasm.Value) (fuel : Nat) :
    Wasm.run fuel (s.physical s.symbolic) (s.symbolic.imports.size + 1) start
      (value :: .i32 (UInt32.ofNat (a.toNat * 2 + 1)) :: tail) env =
    if fuel < 4 then .OutOfFuel else .Success (value :: tail) final := by
  by_cases low : fuel < 4
  · rw [ite_eq_left low]
    apply s.physical_run_main_outOfFuel
    rw [s.entryTape_eq]
    exact dispatch_outOfFuel fuel _ _ low calls.capture calls.miss calls.hit calls.field
      (s.callee_run_zero [value, x] final env)
  · rw [ite_eq_right low]
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
    exact s.physical_run_main_return tail
      (s.entryTape_run f (calls.capture _) (calls.miss _) (calls.hit _) (calls.field _)
        (s.callee_run f x value [] final env))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
