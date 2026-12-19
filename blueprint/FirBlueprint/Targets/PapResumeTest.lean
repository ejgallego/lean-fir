import FirTalos.Correctness.StructuredWasmMachine

/-!
# Structured Wasm projection paths

Exact-step `StructuredWasmStep` paths for projection bodies `[.localGet j, .ret]`
and their fallthrough counterparts `[.localGet j]`, both from arbitrary callee
locals and from `Wasm.Function.toLocals` / `StructuredWasmState.functionEntry`.
-/

open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem localGet_step
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {st : Wasm.Store α} {locals : Wasm.Locals}
    {j : Nat} {v : Wasm.Value} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (hget : locals.get j = some v) :
    StructuredWasmStep m env
      ⟨st, .running locals (.localGet j :: rest), frames⟩
      ⟨st, .running { locals with values := v :: locals.values } rest, frames⟩ := by
  refine .atomic (fuel := 1) trivial ?_
  rw [Wasm.execOne.eq_def]
  simp only [hget]

/-- Execute a projection up to the transfer of control to the saved
continuation. The terminal suffix is skipped. -/
theorem projection_returning {α : Type}
    {m : Wasm.Module} {env : Wasm.HostEnv α} {st : Wasm.Store α}
    {ls : Wasm.Locals} {j : Nat} {v : Wasm.Value}
    {tail : Wasm.Program} {frames : List StructuredWasmFrame}
    (read : ls.get j = some v) :
    FinitePath (StructuredWasmStep m env) 2
      ⟨st, .running ls (.localGet j :: .ret :: tail), frames⟩
      ⟨st, .returning (v :: ls.values), frames⟩ :=
  .cons (localGet_step read) (.single .beginReturn)

private theorem toLocals_get_param
    (fn : Wasm.Function) (args : List Wasm.Value) (j : Nat) (v : Wasm.Value)
    (hlen : args.length = fn.numParams) (hj : j < fn.numParams)
    (harg : args[j]? = some v) :
    (Wasm.Function.toLocals fn args).get j = some v := by
  have hj' : j < args.length := hlen ▸ hj
  simp only [Wasm.Function.toLocals, Wasm.Locals.get, hj', ↓reduceIte, harg]

theorem functionEntry_eq_toLocals
    {α : Type} (fn : Wasm.Function) (st : Wasm.Store α)
    (args tail : List Wasm.Value) (hlen : args.length = fn.numParams) :
    StructuredWasmState.functionEntry fn st (args.reverse ++ tail) =
      ⟨st, .running (Wasm.Function.toLocals fn args) fn.body, []⟩ := by
  have hrevLen : args.reverse.length = fn.numParams := by
    rw [List.length_reverse, hlen]
  simp only [StructuredWasmState.functionEntry, List.take_left' hrevLen, List.reverse_reverse]

/-- Structured execution of a projection body beginning with `[.localGet j, .ret]` from
arbitrary callee `locals` halts in exactly 3 steps (`atomic` `.localGet j`,
`beginReturn`, `haltReturn`) with the store unchanged and empty frames. -/
theorem structuredProjection_ret_path (suffix : Wasm.Program)
    {α : Type} (m : Wasm.Module) (env : Wasm.HostEnv α)
    (st : Wasm.Store α) (locals : Wasm.Locals)
    (j : Nat) (v : Wasm.Value)
    (hget : locals.get j = some v) :
    FinitePath (StructuredWasmStep m env) 3
      ⟨st, .running locals (.localGet j :: .ret :: suffix), []⟩
      ⟨st, .halted (v :: locals.values), []⟩ :=
  (projection_returning hget).trans (.single .haltReturn)

/-- Structured execution of a fallthrough projection body `[.localGet j]` from
arbitrary callee `locals` halts in exactly 2 steps (`atomic` `.localGet j`,
`haltFallthrough`) with the store unchanged and empty frames. -/
theorem structuredProjection_fallthrough_path
    {α : Type} (m : Wasm.Module) (env : Wasm.HostEnv α)
    (st : Wasm.Store α) (locals : Wasm.Locals)
    (j : Nat) (v : Wasm.Value)
    (hget : locals.get j = some v) :
    FinitePath (StructuredWasmStep m env) 2
      ⟨st, .running locals [.localGet j], []⟩
      ⟨st, .halted (v :: locals.values), []⟩ :=
  .cons (localGet_step hget)
    (.cons .haltFallthrough (.refl _))

/-- Connection of `structuredProjection_ret_path` to `Wasm.Function.toLocals`
for any function whose body is `[.localGet j, .ret]`. -/
private theorem structuredProjection_toLocals_ret_path
    {α : Type} (m : Wasm.Module) (env : Wasm.HostEnv α)
    (st : Wasm.Store α) (fn : Wasm.Function)
    (args : List Wasm.Value) (j : Nat) (v : Wasm.Value)
    (hbody : fn.body = [.localGet j, .ret])
    (hlen : args.length = fn.numParams)
    (hj : j < fn.numParams)
    (harg : args[j]? = some v) :
    FinitePath (StructuredWasmStep m env) 3
      ⟨st, .running (Wasm.Function.toLocals fn args) fn.body, []⟩
      ⟨st, .halted [v], []⟩ := by
  rw [hbody]
  exact structuredProjection_ret_path [] m env st (Wasm.Function.toLocals fn args) j v
    (toLocals_get_param fn args j v hlen hj harg)

/-- Connection of `structuredProjection_fallthrough_path` to
`Wasm.Function.toLocals` for any function whose body is `[.localGet j]`. -/
private theorem structuredProjection_toLocals_fallthrough_path
    {α : Type} (m : Wasm.Module) (env : Wasm.HostEnv α)
    (st : Wasm.Store α) (fn : Wasm.Function)
    (args : List Wasm.Value) (j : Nat) (v : Wasm.Value)
    (hbody : fn.body = [.localGet j])
    (hlen : args.length = fn.numParams)
    (hj : j < fn.numParams)
    (harg : args[j]? = some v) :
    FinitePath (StructuredWasmStep m env) 2
      ⟨st, .running (Wasm.Function.toLocals fn args) fn.body, []⟩
      ⟨st, .halted [v], []⟩ := by
  rw [hbody]
  exact structuredProjection_fallthrough_path m env st (Wasm.Function.toLocals fn args) j v
    (toLocals_get_param fn args j v hlen hj harg)

/-- Canonical `StructuredWasmState.functionEntry` specialization of
`structuredProjection_toLocals_ret_path` for reversed argument stack `args.reverse ++ tail`. -/
theorem structuredProjection_functionEntry_ret_path
    {α : Type} (m : Wasm.Module) (env : Wasm.HostEnv α)
    (st : Wasm.Store α) (fn : Wasm.Function)
    (args tail : List Wasm.Value) (j : Nat) (v : Wasm.Value)
    (hbody : fn.body = [.localGet j, .ret])
    (hlen : args.length = fn.numParams)
    (hj : j < fn.numParams)
    (harg : args[j]? = some v) :
    FinitePath (StructuredWasmStep m env) 3
      (StructuredWasmState.functionEntry fn st (args.reverse ++ tail))
      ⟨st, .halted [v], []⟩ := by
  rw [functionEntry_eq_toLocals fn st args tail hlen]
  exact structuredProjection_toLocals_ret_path m env st fn args j v hbody hlen hj harg

/-- Canonical `StructuredWasmState.functionEntry` specialization of
`structuredProjection_toLocals_fallthrough_path` for reversed argument stack
`args.reverse ++ tail`. -/
theorem structuredProjection_functionEntry_fallthrough_path
    {α : Type} (m : Wasm.Module) (env : Wasm.HostEnv α)
    (st : Wasm.Store α) (fn : Wasm.Function)
    (args tail : List Wasm.Value) (j : Nat) (v : Wasm.Value)
    (hbody : fn.body = [.localGet j])
    (hlen : args.length = fn.numParams)
    (hj : j < fn.numParams)
    (harg : args[j]? = some v) :
    FinitePath (StructuredWasmStep m env) 2
      (StructuredWasmState.functionEntry fn st (args.reverse ++ tail))
      ⟨st, .halted [v], []⟩ := by
  rw [functionEntry_eq_toLocals fn st args tail hlen]
  exact structuredProjection_toLocals_fallthrough_path m env st fn args j v hbody hlen hj harg

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
