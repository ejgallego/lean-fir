import FirBlueprint.Targets.ObjectCalleeRun

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

open private physical_imports_length from FirBlueprint.Targets.ObjectCalleeRun

private theorem physical_main_not_import :
    (s.physical s.symbolic).imports[s.symbolic.imports.size + 1]? = none := by
  apply List.getElem?_eq_none
  rw [physical_imports_length s]
  omega

private theorem physical_main_func :
    (s.physical s.symbolic).funcs[s.symbolic.imports.size + 1 - (s.physical s.symbolic).imports.length]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := s.entryTape } := by
  rw [physical_imports_length s]
  have hSub : s.symbolic.imports.size + 1 - s.symbolic.imports.size = 1 := by omega
  rw [hSub]
  rfl

/-- The physical module exports `"main"` at function index `s.symbolic.imports.size + 1`. -/
theorem physical_findExport_main :
    (s.physical s.symbolic).findExport "main" = some (s.symbolic.imports.size + 1) := by
  simp [physical, Wasm.Module.findExport]

/-- Running the exported `"main"` entry of `s.physical s.symbolic` preserves the
fuel budget and returns `b :: tail` whenever `Wasm.exec` on `s.entryTape` returns `[b]`. -/
theorem physical_run_main_return
    {fuel : Nat} {a b : Wasm.Value} {st final : Wasm.Store Host} {env : Wasm.HostEnv Host}
    (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel (s.physical s.symbolic) st
      ⟨[a, b], [.i32 0, .i32 0], []⟩ s.entryTape env = .Return final [b]) :
    Wasm.run fuel (s.physical s.symbolic) (s.symbolic.imports.size + 1)
      st (b :: a :: tail) env = .Success (b :: tail) final := by
  rw [Wasm.run_eq s.physical_main_not_import, s.physical_main_func]
  dsimp only [Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length, List.take, List.drop, List.reverse, List.reverseAux, List.map]
  rw [hExec]
  rfl

/-- Running the exported `"main"` entry of `s.physical s.symbolic` propagates
`.OutOfFuel` directly from `Wasm.exec` on `s.entryTape` at the same fuel level. -/
theorem physical_run_main_outOfFuel
    {fuel : Nat} {a b : Wasm.Value} {st : Wasm.Store Host} {env : Wasm.HostEnv Host}
    (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel (s.physical s.symbolic) st
      ⟨[a, b], [.i32 0, .i32 0], []⟩ s.entryTape env = .OutOfFuel) :
    Wasm.run fuel (s.physical s.symbolic) (s.symbolic.imports.size + 1)
      st (b :: a :: tail) env = .OutOfFuel := by
  rw [Wasm.run_eq s.physical_main_not_import, s.physical_main_func]
  dsimp only [Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length, List.take, List.drop, List.reverse, List.reverseAux, List.map]
  rw [hExec]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
