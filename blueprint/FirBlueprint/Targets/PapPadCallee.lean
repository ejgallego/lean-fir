import Interpreter.Wasm.Semantics.Lemmas
import FirBlueprint.Targets.PairInvariant

/-! Exact fuel-sensitive semantics of calling a two-argument projection callee
`projFn choice` at any in-module function position, and its instantiation to
padded pair modules `mainFn b :: extras.map (fun e => projFn e.2) ++ [projFn q.first]`. -/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation

private theorem execOne_localGet_succ
    {α : Type} (fuel : Nat) (m : Wasm.Module) (st : Wasm.Store α)
    (s : Wasm.Locals) (j : Nat) (v : Wasm.Value) (host : Wasm.HostEnv α)
    (hget : s.get j = some v) :
    Wasm.execOne (fuel + 1) m st s (.localGet j) host =
      .Fallthrough st { s with values := v :: s.values } := by
  rw [Wasm.execOne.eq_def]
  simp only [hget]

private theorem execOne_ret_succ
    {α : Type} (fuel : Nat) (m : Wasm.Module) (st : Wasm.Store α)
    (s : Wasm.Locals) (host : Wasm.HostEnv α) :
    Wasm.execOne (fuel + 1) m st s .ret host = .Return st s.values := by
  rw [Wasm.execOne.eq_def]

private theorem execOne_zero_localGet
    {α : Type} (m : Wasm.Module) (st : Wasm.Store α)
    (s : Wasm.Locals) (j : Nat) (host : Wasm.HostEnv α) :
    Wasm.execOne 0 m st s (.localGet j) host = .OutOfFuel := by
  rw [Wasm.execOne.eq_def]

/-- Running a two-argument projection function `projFn choice` at in-module
slot `idx` (function index `m.imports.length + idx`) returns `.OutOfFuel` at
fuel `0` and `.Success ((if choice then x else y) :: tail) st` at every
positive fuel, for arbitrary imports, store, operands, stack tail, and host
environment. -/
theorem run_projFn_at_idx
    {α : Type} (fuel : Nat) (m : Wasm.Module) (idx : Nat) (choice : Bool)
    (st : Wasm.Store α) (x y : Wasm.Value) (tail : List Wasm.Value) (host : Wasm.HostEnv α)
    (hFunc : m.funcs[idx]? =
      some ({ params := [.i32, .i32], locals := [], results := [.i32],
              body := [.localGet (if choice then 0 else 1), .ret] } : Wasm.Function)) :
    Wasm.run fuel m (m.imports.length + idx) st (y :: x :: tail) host =
      if fuel = 0 then .OutOfFuel
      else .Success ((if choice then x else y) :: tail) st := by
  have hNotImport : m.imports[m.imports.length + idx]? = none :=
    List.getElem?_eq_none (Nat.le_add_right m.imports.length idx)
  rw [Wasm.run_eq hNotImport, Nat.add_sub_cancel_left, hFunc]
  cases fuel with
  | zero =>
    simp only [Wasm.exec, execOne_zero_localGet, ↓reduceIte]
  | succ k =>
    cases choice with
    | false =>
      have hget :
          ({ params := [x, y], locals := [], values := [] } : Wasm.Locals).get 1 = some y := by
        simp [Wasm.Locals.get]
      simp only [Wasm.Function.numParams, Wasm.Function.toLocals,
        List.length_cons, List.length_nil,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_nil, Bool.false_eq_true, ↓reduceIte,
        Wasm.exec, execOne_localGet_succ _ _ _ _ _ _ _ hget, execOne_ret_succ,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]
    | true =>
      have hget :
          ({ params := [x, y], locals := [], values := [] } : Wasm.Locals).get 0 = some x := by
        simp [Wasm.Locals.get]
      simp only [Wasm.Function.numParams, Wasm.Function.toLocals,
        List.length_cons, List.length_nil,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_nil, ↓reduceIte,
        Wasm.exec, execOne_localGet_succ _ _ _ _ _ _ _ hget, execOne_ret_succ,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false]

/-- Running a two-argument projection function `projFn choice` placed
immediately after an arbitrary prefix `prefixFns` (and before any `suffixFns`)
in `m.funcs`, at function index `m.imports.length + prefixFns.length`. -/
theorem run_projFn_after_prefix
    {α : Type} (fuel : Nat) (m : Wasm.Module)
    (prefixFns suffixFns : List Wasm.Function) (choice : Bool)
    (st : Wasm.Store α) (x y : Wasm.Value) (tail : List Wasm.Value) (host : Wasm.HostEnv α)
    (hFuncs : m.funcs = prefixFns ++
      [{ params := [.i32, .i32], locals := [], results := [.i32],
         body := [.localGet (if choice then 0 else 1), .ret] }] ++ suffixFns) :
    Wasm.run fuel m (m.imports.length + prefixFns.length) st (y :: x :: tail) host =
      if fuel = 0 then .OutOfFuel
      else .Success ((if choice then x else y) :: tail) st := by
  have hFunc : m.funcs[prefixFns.length]? =
      some ({ params := [.i32, .i32], locals := [], results := [.i32],
              body := [.localGet (if choice then 0 else 1), .ret] } : Wasm.Function) := by
    rw [hFuncs, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  exact run_projFn_at_idx fuel m prefixFns.length choice st x y tail host hFunc

/-- Instantiation of `run_projFn_after_prefix` to the padded pair module layout
`mainFn b :: extras.map (fun e => projFn e.2) ++ [projFn q.first]`, evaluating
the trailing projection callee at index `m.imports.length + (extras.length + 1)`. -/
theorem run_pad_project_callee
    {α β : Type} (q : Invocation) (fuel : Nat) (m : Wasm.Module)
    (b : Wasm.Program) (extras : List (β × Bool))
    (st : Wasm.Store α) (x y : Wasm.Value) (tail : List Wasm.Value) (host : Wasm.HostEnv α)
    (hFuncs : m.funcs =
      ({ params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b } : Wasm.Function) ::
        extras.map (fun e =>
          ({ params := [.i32, .i32], locals := [], results := [.i32],
             body := [.localGet (if e.2 then 0 else 1), .ret] } : Wasm.Function)) ++
        [{ params := [.i32, .i32], locals := [], results := [.i32],
           body := [.localGet (if q.first then 0 else 1), .ret] }]) :
    Wasm.run fuel m (m.imports.length + (extras.length + 1)) st (y :: x :: tail) host =
      if fuel = 0 then .OutOfFuel
      else .Success ((if q.first then x else y) :: tail) st := by
  let prefixFns : List Wasm.Function :=
    ({ params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := b } : Wasm.Function) ::
      extras.map (fun e =>
        ({ params := [.i32, .i32], locals := [], results := [.i32],
           body := [.localGet (if e.2 then 0 else 1), .ret] } : Wasm.Function))
  have hLen : prefixFns.length = extras.length + 1 := by
    simp [prefixFns]
  have hApp : m.funcs = prefixFns ++
      [{ params := [.i32, .i32], locals := [], results := [.i32],
         body := [.localGet (if q.first then 0 else 1), .ret] }] ++ [] := by
    simpa [prefixFns] using hFuncs
  rw [← hLen]
  exact run_projFn_after_prefix fuel m prefixFns [] q.first st x y tail host hApp

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
