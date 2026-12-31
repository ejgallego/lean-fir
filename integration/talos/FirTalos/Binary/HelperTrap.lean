module

public import Interpreter.Wasm.Semantics.Lemmas
public import Interpreter.Wasm.Wp.Defs

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

/-- A call known to trap establishes any postcondition that accepts that
trap. No instruction in the continuation executes. -/
theorem wp_call_trap {n : Wasm.Module} {id : Nat} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st st' : Wasm.Store Unit} {s : Wasm.Locals} {msg : String}
    (hTrap : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n id st s.values {} = .Trap st' msg)
    (hQ : Q (.Trap st' msg)) :
    Wasm.wp n (.call id :: rest) Q st s {} := by
  unfold Wasm.wp
  obtain ⟨N, hN⟩ := hTrap
  refine ⟨N + 1, fun fuel hle => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [Wasm.exec_call_cons, hN f (by omega)]
  exact hQ

end FirTalos.Linking
