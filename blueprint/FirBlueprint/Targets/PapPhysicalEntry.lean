import FirBlueprint.Targets.PapLiftEntry
import FirBlueprint.Targets.PapPhysicalLayout

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem filteredPhysical_imports_length (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).imports.length = (pairModule q).imports.size :=
  pairModule_adaptedImports_length q

/-- The filtered physical module exports `"main"` at function index
`(pairModule q).imports.size + 1`. -/
theorem filteredPhysical_findExport_main (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).findExport "main" = some ((pairModule q).imports.size + 1) := by
  simp [filteredPhysical, Wasm.Module.findExport]

/-- Running the exported `"main"` entry of `filteredPhysical q b` preserves the
fuel budget and returns `out :: tail` whenever `Wasm.exec` on `b` returns `[out]`. -/
theorem filteredPhysical_run_main_return
    (q : Invocation) (b : Wasm.Program)
    {H : Type} {fuel : Nat} {lhs rhs out : Wasm.Value}
    {st final : Wasm.Store H} {env : Wasm.HostEnv H}
    (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel (filteredPhysical q b) st
      ⟨[lhs, rhs], [.i32 0, .i32 0], []⟩ b env = .Return final [out]) :
    Wasm.run fuel (filteredPhysical q b) ((pairModule q).imports.size + 1)
      st (rhs :: lhs :: tail) env = .Success (out :: tail) final :=
  wasmModule_run_main_return (filteredPhysical_imports_length q b) rfl tail hExec

/-- Running the exported `"main"` entry of `filteredPhysical q b` propagates
`.OutOfFuel` directly from `Wasm.exec` on `b` at the same fuel level. -/
theorem filteredPhysical_run_main_outOfFuel
    (q : Invocation) (b : Wasm.Program)
    {H : Type} {fuel : Nat} {lhs rhs : Wasm.Value}
    {st : Wasm.Store H} {env : Wasm.HostEnv H}
    (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel (filteredPhysical q b) st
      ⟨[lhs, rhs], [.i32 0, .i32 0], []⟩ b env = .OutOfFuel) :
    Wasm.run fuel (filteredPhysical q b) ((pairModule q).imports.size + 1)
      st (rhs :: lhs :: tail) env = .OutOfFuel :=
  wasmModule_run_main_outOfFuel (filteredPhysical_imports_length q b) rfl tail hExec

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
