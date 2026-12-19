import Interpreter.Wasm.Semantics.Lemmas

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

/-- No local read can run at zero fuel, even with an incomplete stack. -/
theorem run_localGet_zero {α : Type} {m : Wasm.Module} {fn : Wasm.Function}
    {ix j : Nat} {rest : Wasm.Program}
    (notImport : m.imports[ix]? = none)
    (found : m.funcs[ix - m.imports.length]? = some fn)
    (shape : fn.body = .localGet j :: rest)
    (stack : List Wasm.Value) (st : Wasm.Store α) (host : Wasm.HostEnv α) :
    Wasm.run 0 m ix st stack host = .OutOfFuel := by
  rw [Wasm.run_eq notImport, found]
  simp only [shape, Wasm.exec, execOne_zero_localGet]

/-- An internal function that reads a local and returns it succeeds at
every positive fuel. Code after the return cannot affect the outcome. -/
theorem run_return_local {α : Type} {m : Wasm.Module} {fn : Wasm.Function}
    {ix j : Nat} {rest : Wasm.Program} {args : List Wasm.Value} {v : Wasm.Value}
    (notImport : m.imports[ix]? = none)
    (found : m.funcs[ix - m.imports.length]? = some fn)
    (shape : fn.body = .localGet j :: .ret :: rest)
    (len : args.length = fn.numParams) (single : fn.results.length = 1)
    (read : (fn.toLocals args).get j = some v)
    (fuel : Nat) (st : Wasm.Store α) (tail : List Wasm.Value) (host : Wasm.HostEnv α) :
    Wasm.run fuel m ix st (args.reverse ++ tail) host =
      if fuel = 0 then .OutOfFuel else .Success (v :: tail) st := by
  cases fuel with
  | zero => exact run_localGet_zero notImport found shape _ _ _
  | succ fuel =>
    rw [Wasm.run_eq notImport, found]
    have count : args.reverse.length = fn.numParams := by rw [List.length_reverse, len]
    simp only [List.take_left' count, List.drop_left' count, List.reverse_reverse, shape,
      Wasm.exec, execOne_localGet_succ _ _ _ _ _ _ _ read, execOne_ret_succ, single,
      List.take_succ_cons, List.take_zero, List.singleton_append, Nat.succ_ne_zero, ↓reduceIte]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
