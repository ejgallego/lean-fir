import FirBlueprint.Targets.PapProjectionRun
import FirBlueprint.Targets.PairPhysicalProjection

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Calling the first internal function `m.funcs[0]? = some (projectionFunc first)`
at index `idx = m.imports.length` with positive fuel returns the selected argument
on top of `tail` without modifying the store or consulting the host environment. -/
theorem module_project_callee_run {H : Type}
    (m : Wasm.Module) (first : Bool) (idx fuel : Nat)
    (hImports : m.imports.length = idx)
    (hFunc : m.funcs[0]? = some (projectionFunc first))
    (a b : Wasm.Value) (tail : List Wasm.Value)
    (st : Wasm.Store H) (env : Wasm.HostEnv H) :
    Wasm.run (fuel + 1) m idx st (b :: a :: tail) env =
      .Success ((if first then a else b) :: tail) st := by
  subst idx
  exact run_return_local (m := m) (fn := projectionFunc first) (args := [a, b])
    (v := if first then a else b)
    (List.getElem?_eq_none (Nat.le_refl _)) (by simpa using hFunc) rfl rfl rfl
    (by cases first <;> rfl) (fuel + 1) st tail env

/-- Calling the first internal function `m.funcs[0]? = some (projectionFunc first)`
at index `idx = m.imports.length` with zero fuel runs out of fuel for any operand stack,
store, and host environment. -/
theorem module_project_callee_run_zero {H : Type}
    (m : Wasm.Module) (first : Bool) (idx : Nat)
    (hImports : m.imports.length = idx)
    (hFunc : m.funcs[0]? = some (projectionFunc first))
    (stack : List Wasm.Value)
    (st : Wasm.Store H) (env : Wasm.HostEnv H) :
    Wasm.run 0 m idx st stack env = .OutOfFuel := by
  subst idx
  exact run_localGet_zero (m := m) (fn := projectionFunc first)
    (List.getElem?_eq_none (Nat.le_refl _)) (by simpa using hFunc) rfl stack st env

private theorem physicalModule_imports_length (q : Invocation) (body : Wasm.Program) :
    (q.physicalModule body).imports.length = q.symbolicModule.imports.size := by
  simp [physicalModule]

private theorem physicalModule_funcs_getElem?_zero (q : Invocation) (body : Wasm.Program) :
    (q.physicalModule body).funcs[0]? = some (projectionFunc q.first) :=
  rfl

/-- Calling the internal projection callee at `q.symbolicModule.imports.size` in
`q.physicalModule body` with positive fuel returns the selected argument on top
of `tail` without modifying the store or consulting the host environment. -/
theorem physicalModule_callee_run {H : Type}
    (q : Invocation) (body : Wasm.Program) (fuel : Nat)
    (a b : Wasm.Value) (tail : List Wasm.Value)
    (st : Wasm.Store H) (env : Wasm.HostEnv H) :
    Wasm.run (fuel + 1) (q.physicalModule body) q.symbolicModule.imports.size st (b :: a :: tail) env =
      .Success ((if q.first then a else b) :: tail) st :=
  module_project_callee_run (q.physicalModule body) q.first q.symbolicModule.imports.size fuel
    (physicalModule_imports_length q body) (physicalModule_funcs_getElem?_zero q body)
    a b tail st env

/-- Calling the internal projection callee at `q.symbolicModule.imports.size` in
`q.physicalModule body` with zero fuel runs out of fuel for any operand stack,
store, and host environment. -/
theorem physicalModule_callee_run_zero {H : Type}
    (q : Invocation) (body : Wasm.Program)
    (stack : List Wasm.Value)
    (st : Wasm.Store H) (env : Wasm.HostEnv H) :
    Wasm.run 0 (q.physicalModule body) q.symbolicModule.imports.size st stack env = .OutOfFuel :=
  module_project_callee_run_zero (q.physicalModule body) q.first q.symbolicModule.imports.size
    (physicalModule_imports_length q body) (physicalModule_funcs_getElem?_zero q body)
    stack st env

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
