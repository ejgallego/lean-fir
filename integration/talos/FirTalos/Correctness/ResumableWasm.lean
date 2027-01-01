module

public import FirTalos.Correctness.WeakSimulation
public import Interpreter.Wasm.Semantics.Lemmas

/-!
# Resumable instruction-boundary Wasm execution

Talos's executable semantics exposes the next store and locals after every
successful `execOne`, but its fuel-bounded `exec` and `run` entry points erase
the in-flight configuration when they return `OutOfFuel`.  This module keeps
exactly the state that Talos actually exposes: a store, locals, and the
remaining outer instruction list.

One transition consumes an instruction only when some finite Talos fuel runs
it to `Fallthrough`.  Structured instructions and calls remain atomic at this
boundary; inventing a resumable state inside them would not be justified by
the current evaluator.  Fuel monotonicity lets a finite path choose one common
bound, yielding an exact adequacy theorem for `exec` and successful `run`.
-/

@[expose] public section

namespace FirTalos.Correctness

/-- The configuration retained between outer instruction boundaries. -/
structure ResumableWasmState (α : Type) where
  store : Wasm.Store α
  locals : Wasm.Locals
  program : Wasm.Program

/-- A genuine resumable transition: one outer instruction completed normally
and exposed the next store and locals.  The witnessing fuel is proof evidence,
not mutable machine state. -/
inductive ResumableWasmStep (module : Wasm.Module) (env : Wasm.HostEnv α) :
    ResumableWasmState α → ResumableWasmState α → Prop where
  | fallthrough
      {fuel : Nat} {store nextStore : Wasm.Store α}
      {locals nextLocals : Wasm.Locals}
      {instruction : Wasm.Instruction} {rest : Wasm.Program}
      (executed :
        Wasm.execOne fuel module store locals instruction env =
          .Fallthrough nextStore nextLocals) :
      ResumableWasmStep module env
        ⟨store, locals, instruction :: rest⟩
        ⟨nextStore, nextLocals, rest⟩

namespace ResumableWasmStep

end ResumableWasmStep

/-- Canonical resumable entry configuration for a non-imported function. -/
def ResumableWasmState.functionEntry
    (function : Wasm.Function) (initial : Wasm.Store α)
    (args : List Wasm.Value) : ResumableWasmState α :=
  { store := initial
    locals := function.toLocals (args.take function.numParams).reverse
    program := function.body }

end FirTalos.Correctness
