import FirBlueprint.Targets.ObjectPhysicalErasure

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

private theorem physical_imports_length :
    (s.physical s.symbolic).imports.length = s.symbolic.imports.size := by
  simp [physical]

private theorem physical_imports_getElem?_size :
    (s.physical s.symbolic).imports[s.symbolic.imports.size]? = none :=
  List.getElem?_eq_none (Nat.le_of_eq s.physical_imports_length)

private theorem physical_funcs_getElem?_callee :
    (s.physical s.symbolic).funcs[s.symbolic.imports.size - (s.physical s.symbolic).imports.length]? =
      some (Invocation.projectionFunc false) := by
  rw [s.physical_imports_length, Nat.sub_self]
  rfl

/-- Calling the internal projection callee at `s.symbolic.imports.size` in
`s.physical s.symbolic` with positive fuel returns the second argument on top
of the caller tail without modifying the store or consulting the host
environment. -/
theorem callee_run (f : Nat) (x b : Wasm.Value) (tail : List Wasm.Value)
    (st : Wasm.Store Host) (env : Wasm.HostEnv Host) :
    Wasm.run (f + 1) (s.physical s.symbolic) s.symbolic.imports.size st (b :: x :: tail) env =
      .Success (b :: tail) st := by
  simp only [Wasm.run, s.physical_imports_getElem?_size, s.physical_funcs_getElem?_callee,
    Invocation.projectionFunc, Wasm.Function.numParams, Wasm.Function.toLocals,
    List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_nil, Bool.false_eq_true, ↓reduceIte,
    Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get]
  rfl

/-- Calling the internal projection callee at `s.symbolic.imports.size` in
`s.physical s.symbolic` with zero fuel runs out of fuel for any operand stack,
store, and host environment. -/
theorem callee_run_zero (stack : List Wasm.Value)
    (st : Wasm.Store Host) (env : Wasm.HostEnv Host) :
    Wasm.run 0 (s.physical s.symbolic) s.symbolic.imports.size st stack env = .OutOfFuel := by
  simp only [Wasm.run, s.physical_imports_getElem?_size, s.physical_funcs_getElem?_callee,
    Invocation.projectionFunc, Bool.false_eq_true, ↓reduceIte,
    Wasm.exec, Wasm.execOne.eq_def]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
