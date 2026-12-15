import FirBlueprint.Targets.PapPhysicalLayout

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem filteredPhysical_imports_length (q : Invocation) (body : Wasm.Program) :
    (filteredPhysical q body).imports.length = (pairModule q).imports.size := by
  simp [filteredPhysical]

private theorem filteredPhysical_imports_getElem?_size (q : Invocation) (body : Wasm.Program) :
    (filteredPhysical q body).imports[(pairModule q).imports.size]? = none :=
  List.getElem?_eq_none (Nat.le_of_eq (filteredPhysical_imports_length q body))

private theorem filteredPhysical_funcs_getElem?_callee (q : Invocation) (body : Wasm.Program) :
    (filteredPhysical q body).funcs[(pairModule q).imports.size - (filteredPhysical q body).imports.length]? =
      some { params := [.i32, .i32]
             locals := []
             results := [.i32]
             body := [.localGet (if q.first then 0 else 1), .ret] } := by
  rw [filteredPhysical_imports_length, Nat.sub_self]
  rfl

/-- Calling the internal projection callee at `(pairModule q).imports.size` in
`filteredPhysical q body` with positive fuel returns the selected argument on
top of `tail` without modifying the store or consulting the host environment. -/
theorem filteredPhysical_callee_run {H : Type}
    (q : Invocation) (body : Wasm.Program) (fuel : Nat)
    (a b : Wasm.Value) (tail : List Wasm.Value)
    (st : Wasm.Store H) (env : Wasm.HostEnv H) :
    Wasm.run (fuel + 1) (filteredPhysical q body) (pairModule q).imports.size st (b :: a :: tail) env =
      .Success ((if q.first then a else b) :: tail) st := by
  simp only [Wasm.run, filteredPhysical_imports_getElem?_size,
    filteredPhysical_funcs_getElem?_callee,
    Wasm.Function.numParams, Wasm.Function.toLocals,
    List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_nil]
  cases h : q.first
  · simp only [Bool.false_eq_true, ↓reduceIte, Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get]
    rfl
  · simp only [↓reduceIte, Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get]
    rfl

/-- Calling the internal projection callee at `(pairModule q).imports.size` in
`filteredPhysical q body` with zero fuel runs out of fuel for any operand stack,
store, and host environment. -/
theorem filteredPhysical_callee_run_zero {H : Type}
    (q : Invocation) (body : Wasm.Program)
    (stack : List Wasm.Value)
    (st : Wasm.Store H) (env : Wasm.HostEnv H) :
    Wasm.run 0 (filteredPhysical q body) (pairModule q).imports.size st stack env = .OutOfFuel := by
  simp only [Wasm.run, filteredPhysical_imports_getElem?_size,
    filteredPhysical_funcs_getElem?_callee,
    Wasm.exec, Wasm.execOne.eq_def]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
