import FirBlueprint.Targets.PapLiftCallee
import FirBlueprint.Targets.PapPhysicalLayout

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem filteredPhysical_imports_length (q : Invocation) (body : Wasm.Program) :
    (filteredPhysical q body).imports.length = (pairModule q).imports.size := by
  simp [filteredPhysical]

/-- Calling the internal projection callee at `(pairModule q).imports.size` in
`filteredPhysical q body` with positive fuel returns the selected argument on
top of `tail` without modifying the store or consulting the host environment. -/
theorem filteredPhysical_callee_run {H : Type}
    (q : Invocation) (body : Wasm.Program) (fuel : Nat)
    (a b : Wasm.Value) (tail : List Wasm.Value)
    (st : Wasm.Store H) (env : Wasm.HostEnv H) :
    Wasm.run (fuel + 1) (filteredPhysical q body) (pairModule q).imports.size st (b :: a :: tail) env =
      .Success ((if q.first then a else b) :: tail) st :=
  module_project_callee_run _ q.first _ fuel (filteredPhysical_imports_length q body) rfl
    a b tail st env

/-- Calling the internal projection callee at `(pairModule q).imports.size` in
`filteredPhysical q body` with zero fuel runs out of fuel for any operand stack,
store, and host environment. -/
theorem filteredPhysical_callee_run_zero {H : Type}
    (q : Invocation) (body : Wasm.Program)
    (stack : List Wasm.Value)
    (st : Wasm.Store H) (env : Wasm.HostEnv H) :
    Wasm.run 0 (filteredPhysical q body) (pairModule q).imports.size st stack env = .OutOfFuel :=
  module_project_callee_run_zero _ q.first _ (filteredPhysical_imports_length q body) rfl
    stack st env

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
