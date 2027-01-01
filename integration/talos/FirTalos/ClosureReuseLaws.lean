module

public import FirTalos.ConcreteReuse

/-!
# Laws of the two operations of a closure application

A return of `closureMatchesReuse` or `closureProjReuse` gives one value and changes only the heap and the application
in progress. A trap leaves the runtime as it was. The proofs that go through all reusing operations use these facts.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Concrete
open Fir.Wasm Fir.Wasm.Concrete

/-- What a return of one of the two operations keeps. -/
structure ApplicationReturn (before after : Wasm.Store Host) (values : List Wasm.Value) : Prop where
  arity : values.length = 1
  marker : after.host.failure? = none
  externals : after.host.externals = before.host.externals
  trace : after.host.runtime.trace = before.host.runtime.trace
  world : after.host.runtime.world = before.host.runtime.world
  globals : after.host.runtime.globals = before.host.runtime.globals

theorem closureMatchesReuse_return {fn : Lean.Name} {arity fixed : Nat} {before after : Wasm.Store Host}
    {args values : List Wasm.Value} (returned : closureMatchesReuse fn arity fixed before args = .Return values after) :
    ApplicationReturn before after values := by
  unfold closureMatchesReuse at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closureProjReuse_return {fn : Lean.Name} {arity fixed index : Nat} {kind : AbiKind} {before after : Wasm.Store Host}
    {args values : List Wasm.Value} (returned : closureProjReuse fn arity fixed index kind before args = .Return values after) :
    ApplicationReturn before after values := by
  unfold closureProjReuse at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closureMatchesReuse_trap {fn : Lean.Name} {arity fixed : Nat} {before after : Wasm.Store Host}
    {args : List Wasm.Value} {msg : String} (trapped : closureMatchesReuse fn arity fixed before args = .Trap after msg) :
    after.host.runtime = before.host.runtime := by
  unfold closureMatchesReuse at trapped
  dsimp only at trapped
  repeat' split at trapped
  all_goals cases trapped
  all_goals rfl

theorem closureProjReuse_trap {fn : Lean.Name} {arity fixed index : Nat} {kind : AbiKind} {before after : Wasm.Store Host}
    {args : List Wasm.Value} {msg : String} (trapped : closureProjReuse fn arity fixed index kind before args = .Trap after msg) :
    after.host.runtime = before.host.runtime := by
  unfold closureProjReuse at trapped
  dsimp only at trapped
  repeat' split at trapped
  all_goals cases trapped
  all_goals rfl

end FirTalos.Concrete
