import FirBlueprint.Targets.PapPhysicalLayout

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem filteredPhysical_imports_length (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).imports.length = (pairModule q).imports.size :=
  pairModule_adaptedImports_length q

private theorem filteredPhysical_main_not_import (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).imports[(pairModule q).imports.size + 1]? = none := by
  apply List.getElem?_eq_none
  rw [filteredPhysical_imports_length q b]
  omega

private theorem filteredPhysical_main_func (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).funcs[(pairModule q).imports.size + 1 -
        (filteredPhysical q b).imports.length]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b } := by
  rw [filteredPhysical_imports_length q b]
  have hSub : (pairModule q).imports.size + 1 - (pairModule q).imports.size = 1 := by omega
  rw [hSub]
  rfl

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
      st (rhs :: lhs :: tail) env = .Success (out :: tail) final := by
  rw [Wasm.run_eq (filteredPhysical_main_not_import q b), filteredPhysical_main_func q b]
  dsimp only [Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length, List.take, List.drop, List.reverse, List.reverseAux, List.map]
  rw [hExec]
  rfl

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
      st (rhs :: lhs :: tail) env = .OutOfFuel := by
  rw [Wasm.run_eq (filteredPhysical_main_not_import q b), filteredPhysical_main_func q b]
  dsimp only [Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length, List.take, List.drop, List.reverse, List.reverseAux, List.map]
  rw [hExec]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
