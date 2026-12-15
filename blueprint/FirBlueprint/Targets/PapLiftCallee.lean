import FirBlueprint.Targets.PairPhysicalProjection

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem module_imports_getElem?_eq_none {m : Wasm.Module} {idx : Nat}
    (hImports : m.imports.length = idx) :
    m.imports[idx]? = none :=
  List.getElem?_eq_none (Nat.le_of_eq hImports)

private theorem module_funcs_getElem?_sub_eq_zero {m : Wasm.Module} {idx : Nat}
    {fn : Wasm.Function}
    (hImports : m.imports.length = idx)
    (hFunc : m.funcs[0]? = some fn) :
    m.funcs[idx - m.imports.length]? = some fn := by
  rw [hImports, Nat.sub_self]
  exact hFunc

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
  have hImp := module_imports_getElem?_eq_none hImports
  have hFn := module_funcs_getElem?_sub_eq_zero hImports hFunc
  simp only [Wasm.run, hImp, hFn, projectionFunc,
    Wasm.Function.numParams, Wasm.Function.toLocals,
    List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_nil]
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte, Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get]
    rfl
  · simp only [↓reduceIte, Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get]
    rfl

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
  have hImp := module_imports_getElem?_eq_none hImports
  have hFn := module_funcs_getElem?_sub_eq_zero hImports hFunc
  simp only [Wasm.run, hImp, hFn, projectionFunc, Wasm.exec, Wasm.execOne.eq_def]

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
