import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteSupportedExportCorrectness

/-! Generalized entry invocation for a Wasm module whose `"main"` entry occupies
local function index `0` (`m.funcs[0]?`, function index `m.imports.length`) with
two `i32` parameters, two `i32` locals, and one `i32` result.

In Talos's `Wasm.run`, calling a defined function executes `Wasm.exec` at the
same fuel level (no fuel decrement on entry), so an exact `fuel < required`
cutoff on `Wasm.exec` lifts directly to the same `fuel < required` cutoff on
`Wasm.run`. -/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation
open FirTalos.Concrete

private theorem wasmModule_main0_not_import (m : Wasm.Module) :
    m.imports[m.imports.length]? = none :=
  List.getElem?_eq_none (Nat.le_refl _)

private theorem wasmModule_main0_func {m : Wasm.Module} {b : Wasm.Program}
    (hFunc : m.funcs[0]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b }) :
    m.funcs[m.imports.length - m.imports.length]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b } := by
  rw [Nat.sub_self]
  exact hFunc

/-- Running function index `m.imports.length` of any Wasm module whose first
defined function has two `i32` parameters, two `i32` locals, one `i32` result,
and body `b` preserves fuel and returns `word :: tail` whenever `Wasm.exec` on
`b` returns `[word]`. -/
theorem wasmModule_run_main0_return
    {m : Wasm.Module} {b : Wasm.Program}
    (hFunc : m.funcs[0]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b })
    {H : Type} {env : Wasm.HostEnv H} {fuel : Nat} {x y word : Wasm.Value}
    {initial final : Wasm.Store H} (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel m initial ⟨[x, y], [.i32 0, .i32 0], []⟩ b env =
      .Return final [word]) :
    Wasm.run fuel m m.imports.length initial (y :: x :: tail) env =
      .Success (word :: tail) final := by
  rw [Wasm.run_eq (wasmModule_main0_not_import m), wasmModule_main0_func hFunc]
  dsimp only [Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length, List.take, List.drop, List.reverse, List.reverseAux, List.map]
  rw [hExec]
  rfl

/-- Running function index `m.imports.length` of any Wasm module whose first
defined function has two `i32` parameters, two `i32` locals, one `i32` result,
and body `b` propagates `.OutOfFuel` directly from `Wasm.exec` on `b` at the
same fuel level. -/
theorem wasmModule_run_main0_outOfFuel
    {m : Wasm.Module} {b : Wasm.Program}
    (hFunc : m.funcs[0]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b })
    {H : Type} {env : Wasm.HostEnv H} {fuel : Nat} {x y : Wasm.Value}
    {initial : Wasm.Store H} (tail : List Wasm.Value)
    (hExec : Wasm.exec fuel m initial ⟨[x, y], [.i32 0, .i32 0], []⟩ b env = .OutOfFuel) :
    Wasm.run fuel m m.imports.length initial (y :: x :: tail) env = .OutOfFuel := by
  rw [Wasm.run_eq (wasmModule_main0_not_import m), wasmModule_main0_func hFunc]
  dsimp only [Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.ValueType.zero,
    List.length, List.take, List.drop, List.reverse, List.reverseAux, List.map]
  rw [hExec]

/-- Exact `Wasm.run` behavior for function index `m.imports.length` across all
fuels and caller operand tails `tail`: because `Wasm.run` executes `Wasm.exec`
without consuming an extra unit of fuel, an exact `fuel < required` cutoff on
`b` transfers unchanged to `Wasm.run`. -/
theorem wasmModule_run_main0_exact
    {m : Wasm.Module} {b : Wasm.Program}
    (hFunc : m.funcs[0]? =
      some { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b })
    {H : Type} {env : Wasm.HostEnv H} {required : Nat} {x y word : Wasm.Value}
    {initial final : Wasm.Store H} (tail : List Wasm.Value)
    (hExec : ∀ fuel,
      Wasm.exec fuel m initial ⟨[x, y], [.i32 0, .i32 0], []⟩ b env =
        if fuel < required then .OutOfFuel else .Return final [word])
    (fuel : Nat) :
    Wasm.run fuel m m.imports.length initial (y :: x :: tail) env =
      if fuel < required then .OutOfFuel else .Success (word :: tail) final := by
  have hAt := hExec fuel
  by_cases hLow : fuel < required
  · simp only [hLow, ↓reduceIte] at hAt ⊢
    exact wasmModule_run_main0_outOfFuel hFunc tail hAt
  · simp only [hLow, ↓reduceIte] at hAt ⊢
    exact wasmModule_run_main0_return hFunc tail hAt

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
