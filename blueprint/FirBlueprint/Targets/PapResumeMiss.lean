import FirBlueprint.Targets.PapPathCompare
import FirBlueprint.Targets.PapPathReachable
import FirTalos.Correctness.StructuredWasmMachine

/-!
# Irreducible miss endpoints for closure-dispatch comparison

This target module establishes two structural consequences for the miss branch
of `PapTargets.DispatchComparison`:

1. Polymorphically over any host state `α`, a `StructuredWasmState α` poised at
   `.unreachable :: rest` admits no `StructuredWasmStep` successor (by direct
   reduction of Talos `Wasm.execOne`), so every outgoing `FinitePath` from it
   has length `0` and stays at that exact configuration.
2. Specializing `DispatchComparison` under `¬ hasMatcher` yields actual finite
   structured Wasm paths for both the original and filtered dispatch tapes,
   with the filtered step count at most the original step count, both ending in
   irreducible (no-successor), non-halted configurations in the original store,
   without any target-determinism assumption.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Any structured Wasm configuration poised at `.unreachable` admits no
`StructuredWasmStep` successor, because `.unreachable` is an atomic instruction
whose Talos `execOne` evaluation never produces `.Fallthrough` for any fuel. -/
theorem structuredWasm_unreachable_no_step
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {st : Wasm.Store α} {locals : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} :
    ¬ ∃ next, StructuredWasmStep m env
      ⟨st, .running locals (.unreachable :: rest), frames⟩ next := by
  rintro ⟨next, step⟩
  cases step with
  | @atomic fuel _ _ _ _ _ _ _ _ executed =>
      cases fuel with
      | zero =>
          simp only [Wasm.execOne.eq_def] at executed
          cases executed
      | succ fuel' =>
          simp only [Wasm.execOne.eq_def] at executed
          cases executed

/-- Every finite structured Wasm execution path starting at a configuration
poised at `.unreachable` takes zero steps and stays at that exact
configuration. -/
theorem structuredWasm_unreachable_finitePath_eq
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {st : Wasm.Store α} {locals : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {k : Nat}
    {after : StructuredWasmState α}
    (path : FinitePath (StructuredWasmStep m env) k
      ⟨st, .running locals (.unreachable :: rest), frames⟩ after) :
    k = 0 ∧ after = ⟨st, .running locals (.unreachable :: rest), frames⟩ := by
  cases path with
  | refl =>
      exact ⟨rfl, rfl⟩
  | cons head _ =>
      exact (structuredWasm_unreachable_no_step ⟨_, head⟩).elim

private theorem unreachable_dispatch_endpoint_no_step
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {st : Wasm.Store α} {locals : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} (count : Nat) :
    ¬ ∃ next, StructuredWasmStep m env
      ⟨st, .running locals (if count = 0 then [.unreachable] ++ rest else [.unreachable]),
        frames⟩ next := by
  by_cases h : count = 0
  · simp only [h, ↓reduceIte, List.cons_append, List.nil_append]
    exact structuredWasm_unreachable_no_step
  · simp only [h, ↓reduceIte]
    exact structuredWasm_unreachable_no_step

/-- On the miss branch (`¬ hasMatcher`), `DispatchComparison` produces two
actual finite structured Wasm execution paths—for the original and filtered
dispatch tapes, with the filtered step count at most the original step count—
both ending at irreducible (no-successor), non-halted configurations in the
original store `initial`, without any hypothesis of target determinism. -/
theorem dispatchComparison_miss_irreducible_paths
    {m : Wasm.Module} {host : Wasm.HostEnv Host}
    {initial : Wasm.Store Host} {locals : Wasm.Locals}
    {frames : List StructuredWasmFrame}
    {full short rest : Wasm.Program} {hasMatcher : Prop}
    {selected : Wasm.Store Host → Wasm.Program → Prop}
    (comparison : DispatchComparison m host initial locals frames
      full short rest hasMatcher selected)
    (noMatcher : ¬ hasMatcher) :
    ∃ (fullSteps shortSteps : Nat)
      (fullEnd shortEnd : StructuredWasmState Host),
      shortSteps ≤ fullSteps ∧
      FinitePath (StructuredWasmStep m host) fullSteps
        ⟨initial, .running locals full, frames⟩ fullEnd ∧
      FinitePath (StructuredWasmStep m host) shortSteps
        ⟨initial, .running locals short, frames⟩ shortEnd ∧
      fullEnd.store = initial ∧
      shortEnd.store = initial ∧
      (∀ values, fullEnd.control ≠ .halted values) ∧
      (∀ values, shortEnd.control ≠ .halted values) ∧
      (¬ ∃ next, StructuredWasmStep m host fullEnd next) ∧
      (¬ ∃ next, StructuredWasmStep m host shortEnd next) := by
  rcases comparison with ⟨n, k, after, body, hkn, _, hmiss, fullPath, shortPath⟩
  obtain ⟨hstore, hbody⟩ := hmiss noMatcher
  rw [hstore, hbody] at fullPath shortPath
  refine ⟨3 * n, 3 * k,
    ⟨initial, .running locals (if n = 0 then [.unreachable] ++ rest else [.unreachable]),
      dispatchFrames locals rest frames n⟩,
    ⟨initial, .running locals (if k = 0 then [.unreachable] ++ rest else [.unreachable]),
      dispatchFrames locals rest frames k⟩,
    Nat.mul_le_mul_left 3 hkn, fullPath, shortPath, rfl, rfl,
    (fun _ h => by cases h), (fun _ h => by cases h),
    unreachable_dispatch_endpoint_no_step n,
    unreachable_dispatch_endpoint_no_step k⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
