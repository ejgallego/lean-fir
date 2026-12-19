import FirTalos.ConcreteStructuredSimulation

/-!
# Polymorphic structured-Wasm call entry, return, and result-store steps

Small-step `StructuredWasmStep` lemmas for entering an in-module Wasm call,
returning a single physical result via either fallthrough (`.leaveCall`) or
explicit return (`.returnCall`), and storing that result into a caller local
via `.localSet`.  All lemmas are polymorphic in the host store type, make no
equality assumptions on the callee's discarded stack tail, and preserve
arbitrary outer `StructuredWasmFrame` stacks.
-/

open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open FirTalos.Concrete

/-- Reading the initial local at a parameter position yields its argument. -/
theorem read_param {vs : List Wasm.Value} {fn : Wasm.Function} {i : Nat} {v : Wasm.Value}
    (found : vs[i]? = some v) : (fn.toLocals vs).get i = some v := by
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  simpa only [Wasm.Function.toLocals, Wasm.Locals.get, lt, ↓reduceIte] using found

/-- Entering an in-module structured Wasm call pops `args.reverse` from the
caller's operand stack, initializes the callee's locals with `args`, and pushes
the exact `.call` continuation frame onto `frames`. -/
theorem papResume_enterCall_step
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {st : Wasm.Store α} {locals : Wasm.Locals}
    {ix : Nat} {fn : Wasm.Function} {args : List Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (notImport : m.imports.length ≤ ix)
    (found : m.funcs[ix - m.imports.length]? = some fn)
    (arity : args.length = fn.numParams) :
    StructuredWasmStep m env
      ⟨st, .running { locals with values := args.reverse ++ locals.values }
        (.call ix :: rest), frames⟩
      ⟨st, .running (Wasm.Function.toLocals fn args) fn.body,
        .call fn.results.length locals.values
          { locals with values := args.reverse ++ locals.values } rest :: frames⟩ := by
  have notImp : m.imports[ix]? = none := List.getElem?_eq_none notImport
  have hStep :=
    StructuredWasmStep.enterCall (module := m) (env := env) (store := st)
      (locals := { locals with values := args.reverse ++ locals.values })
      (rest := rest) (frames := frames) notImp found
  have hRevLen : args.reverse.length = fn.numParams := by
    rw [List.length_reverse, arity]
  have hTake : (args.reverse ++ locals.values).take fn.numParams = args.reverse :=
    List.take_left' hRevLen
  have hDrop : (args.reverse ++ locals.values).drop fn.numParams = locals.values :=
    List.drop_left' hRevLen
  simpa [hTake, hDrop, List.reverse_reverse] using hStep

/-- Callee fallthrough (`.leaveCall`) of a 1-result call restores
`callerLocals` with `physical :: callerRemainder`, ignoring any callee stack
`tail` and preserving arbitrary outer `frames`. -/
private theorem papResume_leaveCall_step
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {after : Wasm.Store α} {calleeDone callerLocals : Wasm.Locals}
    {callerRemainder tail : List Wasm.Value} {physical : Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (calleeValues : calleeDone.values = physical :: tail) :
    StructuredWasmStep m env
      ⟨after, .running calleeDone [],
        .call 1 callerRemainder callerLocals rest :: frames⟩
      ⟨after, .running { callerLocals with values := physical :: callerRemainder } rest,
        frames⟩ := by
  have hStep :=
    StructuredWasmStep.leaveCall (module := m) (env := env) (store := after)
      (resultArity := 1) (callerRemainder := callerRemainder)
      (callerLocals := callerLocals) (locals := calleeDone)
      (rest := rest) (frames := frames)
  simpa [calleeValues] using hStep

/-- Explicit callee return (`.returnCall`) of a 1-result call restores
`callerLocals` with `physical :: callerRemainder`, ignoring any callee stack
`tail` and preserving arbitrary outer `frames`. -/
private theorem papResume_returnCall_step
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {after : Wasm.Store α} {callerLocals : Wasm.Locals}
    {callerRemainder tail : List Wasm.Value} {physical : Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame} :
    StructuredWasmStep m env
      ⟨after, .returning (physical :: tail),
        .call 1 callerRemainder callerLocals rest :: frames⟩
      ⟨after, .running { callerLocals with values := physical :: callerRemainder } rest,
        frames⟩ := by
  have hStep :=
    StructuredWasmStep.returnCall (module := m) (env := env) (store := after)
      (values := physical :: tail) (resultArity := 1)
      (callerRemainder := callerRemainder) (callerLocals := callerLocals)
      (rest := rest) (frames := frames)
  simpa using hStep

/-- Executing `.localSet ri` from a resumed caller state pops `physical` into
local slot `ri` and restores `callerRemainder` on the operand stack. -/
private theorem papResume_localSet_step
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {after : Wasm.Store α} {callerLocals updated : Wasm.Locals}
    {callerRemainder : List Wasm.Value} {ri : Nat} {physical : Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (hSet : callerLocals.set? ri physical = some updated) :
    StructuredWasmStep m env
      ⟨after, .running { callerLocals with values := physical :: callerRemainder }
        (.localSet ri :: rest), frames⟩
      ⟨after, .running { updated with values := callerRemainder } rest, frames⟩ := by
  apply StructuredWasmStep.atomic (fuel := 1)
  · trivial
  · simp only [Wasm.execOne.eq_def, locals_set?_with_values (physical :: callerRemainder) hSet]

/-- Exact 2-step `FinitePath` from callee fallthrough (`.leaveCall`) through
`.localSet ri` to the caller's continuation `rest`. -/
private theorem papResume_leaveCall_localSet_path
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {after : Wasm.Store α} {calleeDone callerLocals updated : Wasm.Locals}
    {callerRemainder tail : List Wasm.Value} {ri : Nat} {physical : Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (calleeValues : calleeDone.values = physical :: tail)
    (hSet : callerLocals.set? ri physical = some updated) :
    FinitePath (StructuredWasmStep m env) 2
      ⟨after, .running calleeDone [],
        .call 1 callerRemainder callerLocals (.localSet ri :: rest) :: frames⟩
      ⟨after, .running { updated with values := callerRemainder } rest, frames⟩ :=
  .cons (papResume_leaveCall_step calleeValues)
    (.single (papResume_localSet_step hSet))

/-- Exact 2-step `FinitePath` from explicit callee return (`.returnCall`)
through `.localSet ri` to the caller's continuation `rest`. -/
private theorem papResume_returnCall_localSet_path
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {after : Wasm.Store α} {callerLocals updated : Wasm.Locals}
    {callerRemainder tail : List Wasm.Value} {ri : Nat} {physical : Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (hSet : callerLocals.set? ri physical = some updated) :
    FinitePath (StructuredWasmStep m env) 2
      ⟨after, .returning (physical :: tail),
        .call 1 callerRemainder callerLocals (.localSet ri :: rest) :: frames⟩
      ⟨after, .running { updated with values := callerRemainder } rest, frames⟩ :=
  .cons papResume_returnCall_step
    (.single (papResume_localSet_step hSet))

/-- Exact 2-step `FinitePath` from callee fallthrough (`.leaveCall`) through
`.localSet ri` for a `.call` frame whose saved caller record differs from
`locals` only in its operand stack (as produced by `papResume_enterCall_step`). -/
theorem papResume_leaveCall_localSet_saved_path
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {after : Wasm.Store α} {calleeDone locals updated : Wasm.Locals}
    {savedValues tail : List Wasm.Value} {ri : Nat} {physical : Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (calleeValues : calleeDone.values = physical :: tail)
    (hSet : locals.set? ri physical = some updated) :
    FinitePath (StructuredWasmStep m env) 2
      ⟨after, .running calleeDone [],
        .call 1 locals.values { locals with values := savedValues }
          (.localSet ri :: rest) :: frames⟩
      ⟨after, .running { updated with values := locals.values } rest, frames⟩ :=
  papResume_leaveCall_localSet_path (updated := { updated with values := savedValues })
    calleeValues (locals_set?_with_values savedValues hSet)

/-- Exact 2-step `FinitePath` from explicit callee return (`.returnCall`)
through `.localSet ri` for a `.call` frame whose saved caller record differs
from `locals` only in its operand stack (as produced by
`papResume_enterCall_step`). -/
theorem papResume_returnCall_localSet_saved_path
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {after : Wasm.Store α} {locals updated : Wasm.Locals}
    {savedValues tail : List Wasm.Value} {ri : Nat} {physical : Wasm.Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (hSet : locals.set? ri physical = some updated) :
    FinitePath (StructuredWasmStep m env) 2
      ⟨after, .returning (physical :: tail),
        .call 1 locals.values { locals with values := savedValues }
          (.localSet ri :: rest) :: frames⟩
      ⟨after, .running { updated with values := locals.values } rest, frames⟩ :=
  papResume_returnCall_localSet_path (updated := { updated with values := savedValues })
    (locals_set?_with_values savedValues hSet)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
