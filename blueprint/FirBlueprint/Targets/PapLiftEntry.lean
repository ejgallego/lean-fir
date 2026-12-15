import FirBlueprint.Targets.PairScheduleAdapter

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem wasmModule_main_not_import {m : Wasm.Module} {n : Nat}
    (hImports : m.imports.length = n) :
    m.imports[n + 1]? = none := by
  apply List.getElem?_eq_none
  omega

private theorem wasmModule_main_func {m : Wasm.Module} {n : Nat} {b : Wasm.Program}
    (hImports : m.imports.length = n)
    (hFunc : m.funcs[1]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b }) :
    m.funcs[n + 1 - m.imports.length]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b } := by
  have hSub : n + 1 - m.imports.length = 1 := by omega
  rw [hSub]
  exact hFunc

/-- Running function index `n + 1` of any Wasm module with `n` imports and
two-argument, two-local `i32`-returning entry body `b` at local index `1`
preserves the fuel budget and returns `z :: tail` whenever `Wasm.exec` on `b`
returns `[z]`. -/
theorem wasmModule_run_main_return
    {m : Wasm.Module} {n : Nat} {b : Wasm.Program}
    (hImports : m.imports.length = n)
    (hFunc : m.funcs[1]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b })
    {H : Type} {env : Wasm.HostEnv H} {fuel : Nat} {x y z : Wasm.Value}
    {st final : Wasm.Store H} (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel m st ⟨[x, y], [.i32 0, .i32 0], []⟩ b env = .Return final [z]) :
    Wasm.run fuel m (n + 1) st (y :: x :: tail) env = .Success (z :: tail) final := by
  rw [Wasm.run_eq (wasmModule_main_not_import hImports), wasmModule_main_func hImports hFunc]
  dsimp only [Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length, List.take, List.drop, List.reverse, List.reverseAux, List.map]
  rw [hExec]
  rfl

/-- Running function index `n + 1` of any Wasm module with `n` imports and
two-argument, two-local `i32`-returning entry body `b` at local index `1`
propagates `.OutOfFuel` directly from `Wasm.exec` on `b` at the same fuel
level. -/
theorem wasmModule_run_main_outOfFuel
    {m : Wasm.Module} {n : Nat} {b : Wasm.Program}
    (hImports : m.imports.length = n)
    (hFunc : m.funcs[1]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b })
    {H : Type} {env : Wasm.HostEnv H} {fuel : Nat} {x y : Wasm.Value}
    {st : Wasm.Store H} (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel m st ⟨[x, y], [.i32 0, .i32 0], []⟩ b env = .OutOfFuel) :
    Wasm.run fuel m (n + 1) st (y :: x :: tail) env = .OutOfFuel := by
  rw [Wasm.run_eq (wasmModule_main_not_import hImports), wasmModule_main_func hImports hFunc]
  dsimp only [Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length, List.take, List.drop, List.reverse, List.reverseAux, List.map]
  rw [hExec]

private theorem physicalModule_imports_length (q : Invocation) (b : Wasm.Program) :
    (q.physicalModule b).imports.length = q.symbolicModule.imports.size := by
  simp [physicalModule]

/-- The ordinary physical module `q.physicalModule b` exports `"main"` at
function index `q.symbolicModule.imports.size + 1`. -/
theorem physicalModule_findExport_main (q : Invocation) (b : Wasm.Program) :
    (q.physicalModule b).findExport "main" = some (q.symbolicModule.imports.size + 1) := by
  simp [physicalModule, Wasm.Module.findExport]

/-- Running the exported `"main"` entry of `q.physicalModule b` preserves the
fuel budget and returns `z :: tail` whenever `Wasm.exec` on `b` returns `[z]`. -/
theorem physicalModule_run_main_return
    (q : Invocation) (b : Wasm.Program)
    {H : Type} {env : Wasm.HostEnv H} {fuel : Nat} {x y z : Wasm.Value}
    {st final : Wasm.Store H} (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel (q.physicalModule b) st
      ⟨[x, y], [.i32 0, .i32 0], []⟩ b env = .Return final [z]) :
    Wasm.run fuel (q.physicalModule b) (q.symbolicModule.imports.size + 1)
      st (y :: x :: tail) env = .Success (z :: tail) final :=
  wasmModule_run_main_return (physicalModule_imports_length q b) rfl tail hExec

/-- Running the exported `"main"` entry of `q.physicalModule b` propagates
`.OutOfFuel` directly from `Wasm.exec` on `b` at the same fuel level. -/
theorem physicalModule_run_main_outOfFuel
    (q : Invocation) (b : Wasm.Program)
    {H : Type} {env : Wasm.HostEnv H} {fuel : Nat} {x y : Wasm.Value}
    {st : Wasm.Store H} (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel (q.physicalModule b) st
      ⟨[x, y], [.i32 0, .i32 0], []⟩ b env = .OutOfFuel) :
    Wasm.run fuel (q.physicalModule b) (q.symbolicModule.imports.size + 1)
      st (y :: x :: tail) env = .OutOfFuel :=
  wasmModule_run_main_outOfFuel (physicalModule_imports_length q b) rfl tail hExec

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
