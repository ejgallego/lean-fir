import FirTalos.Correctness.StructuredWasmMachine
import FirTalos.Correctness.WeakSimulation

/-!
# Invert the last transition of an exact path to a top-level halt
-/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open FirTalos.Correctness

/-- Single-step inversion for transitions entering a top-level halted state. -/
private theorem structuredWasmStep_to_halted_inv
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {s : StructuredWasmState α} {after : Wasm.Store α} {vs : List Wasm.Value}
    (hStep : StructuredWasmStep m env s ⟨after, .halted vs, []⟩) :
    (∃ done : Wasm.Locals,
        done.values = vs ∧ s = ⟨after, .running done [], []⟩) ∨
      s = ⟨after, .returning vs, []⟩ := by
  cases hStep with
  | @haltFallthrough _ done =>
      exact Or.inl ⟨done, rfl, rfl⟩
  | haltReturn =>
      exact Or.inr rfl

private theorem finitePath_snoc_inv
    {β : Type _} {step : β → β → Prop} {n : Nat} {s₀ s₂ : β}
    (hPath : FinitePath step (n + 1) s₀ s₂) :
    ∃ s₁, FinitePath step n s₀ s₁ ∧ step s₁ s₂ := by
  induction n generalizing s₀ with
  | zero =>
      cases hPath with
      | cons hHead hTail =>
          cases hTail
          exact ⟨s₀, .refl s₀, hHead⟩
  | succ n ih =>
      cases hPath with
      | cons hHead hTail =>
          obtain ⟨s₁, hPrefix, hLast⟩ := ih hTail
          exact ⟨s₁, .cons hHead hPrefix, hLast⟩

/-- Polymorphic exact-length inversion for any finite structured-Wasm path from
a running configuration to a top-level halted configuration.  The final step is
either top-level fallthrough (`haltFallthrough`) or top-level explicit return
(`haltReturn`), with no determinism or equality assumed between the two. -/
theorem finitePath_running_to_halted_inv
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {k : Nat} {st after : Wasm.Store α}
    {locals : Wasm.Locals} {prog : Wasm.Program}
    {frames : List StructuredWasmFrame} {vs : List Wasm.Value}
    (hPath :
      FinitePath (StructuredWasmStep m env) k
        ⟨st, .running locals prog, frames⟩
        ⟨after, .halted vs, []⟩) :
    ∃ n : Nat,
      k = n + 1 ∧
        ((∃ done : Wasm.Locals,
            done.values = vs ∧
              FinitePath (StructuredWasmStep m env) n
                ⟨st, .running locals prog, frames⟩
                ⟨after, .running done [], []⟩) ∨
          FinitePath (StructuredWasmStep m env) n
            ⟨st, .running locals prog, frames⟩
            ⟨after, .returning vs, []⟩) := by
  cases k with
  | zero =>
      cases hPath
  | succ n =>
      obtain ⟨s₁, hPrefix, hLast⟩ := finitePath_snoc_inv hPath
      rcases structuredWasmStep_to_halted_inv hLast with
        ⟨done, hVals, rfl⟩ | rfl
      · exact ⟨n, rfl, Or.inl ⟨done, hVals, hPrefix⟩⟩
      · exact ⟨n, rfl, Or.inr hPrefix⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
