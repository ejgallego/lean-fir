import FirBlueprint.Targets.PapResumeRead

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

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

/-- Under ordinary in-module function lookup, any projection declaration body
(`DeclarationBodyWP` for `.return id`) succeeds at every positive fuel
`fuel + 1`, returning its single physical result atop an arbitrary caller
operand `tail` and leaving the store at `finish` (`finish = start`). Any
terminal suffix after `.ret` is ignored. -/
theorem projection_run_succ
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {m : Wasm.Module} {host : Wasm.HostEnv Host} {rt : RuntimeState}
    {env : Env} {id : FVarId} {fn : Wasm.Function} {start finish : Wasm.Store Host}
    {w : RefinementWitness} {args : List Wasm.Value} {physical : Wasm.Value}
    (wp : DeclarationBodyWP ctx sm sf m host rt env (.return id) fn start finish w
      args.reverse physical)
    {ix : Nat}
    (notImport : m.imports[ix]? = none)
    (found : m.funcs[ix - m.imports.length]? = some fn)
    (tail : List Wasm.Value) (fuel : Nat) :
    Wasm.run (fuel + 1) m ix start (args.reverse ++ tail) host =
      .Success (physical :: tail) finish := by
  have single : fn.results.length = 1 := wp.2.1
  obtain ⟨sameStore, len, j, rest, shape, read⟩ := projection_body_read wp
  have revLen : args.reverse.length = fn.numParams := by
    rw [List.length_reverse, len]
  rw [Wasm.run_eq notImport, found]
  simp only [List.take_left' revLen, List.drop_left' revLen, List.reverse_reverse, shape,
    Wasm.exec, execOne_localGet_succ _ _ _ _ _ _ _ read, execOne_ret_succ, single,
    List.take_succ_cons, List.take_zero, List.singleton_append, sameStore]

/-- Under the same ordinary in-module function lookup, any projection
declaration body runs out of fuel at fuel `0`. -/
theorem projection_run_zero
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {m : Wasm.Module} {host : Wasm.HostEnv Host} {rt : RuntimeState}
    {env : Env} {id : FVarId} {fn : Wasm.Function} {start finish : Wasm.Store Host}
    {w : RefinementWitness} {args : List Wasm.Value} {physical : Wasm.Value}
    (wp : DeclarationBodyWP ctx sm sf m host rt env (.return id) fn start finish w
      args.reverse physical)
    {ix : Nat}
    (notImport : m.imports[ix]? = none)
    (found : m.funcs[ix - m.imports.length]? = some fn)
    (tail : List Wasm.Value) :
    Wasm.run 0 m ix start (args.reverse ++ tail) host = .OutOfFuel := by
  obtain ⟨_, _, j, rest, shape, _⟩ := projection_body_read wp
  rw [Wasm.run_eq notImport, found]
  simp only [shape, Wasm.exec, execOne_zero_localGet]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
