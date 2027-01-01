module

public import FirTalos.Simulation

/-!
# From a local machine execution to an indexed simulation segment

A successful instruction cannot observe the clock. Only trap classification
uses the index. A finite prefix from a local execution can therefore serve
as the next segment at any absolute position in a simulation.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Fir.LeanIR Fir.Compiler Fir.Compiler.Simulation
open FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation

variable {σ E R : Type}
  {isAtomic : Wasm.Instruction → Bool} {trace : Wasm.Store σ → Array E}
  {world : Wasm.Store σ → Nat}
  {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
  {classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
  {wm : Wasm.Module} {env : Wasm.HostEnv σ}
  {before after : StructuredWasmState σ}

theorem success_at_time {i : Nat}
    (ok : targetStepWithTerminal isAtomic trace terminal classify wm env i before = .inr after)
    (j : Nat) :
    targetStepWithTerminal isAtomic trace terminal classify wm env j before = .inr after := by
  unfold targetStepWithTerminal at ok ⊢
  dsimp only at ok ⊢
  split at ok <;> first | contradiction | exact ok | skip
  all_goals
    split at ok <;> first
    | contradiction
    | exact ok
    | split at ok <;> first | contradiction | exact ok | simp only [*, ↓reduceIte]

variable (law : TraceStepLaw
    (fun n st => targetStepWithTerminal isAtomic trace terminal classify wm env n st)
    (fun s => trace s.store) (fun s => world s.store))

/-- The trajectory before a successful endpoint consists entirely of
running states, with the given machine executing each edge. -/
def atOffset
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (s : StructuredWasmState σ) (k : Nat) : StructuredWasmState σ :=
  match atTime step s k with
  | .inl _ => s
  | .inr t => t

theorem running_prefix {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {k len : Nat} (done : atTime step before len = .inr after) (le : k ≤ len) :
    atTime step before k = .inr (atOffset step before k) := by
  unfold atOffset
  cases run : atTime step before k with
  | inl b =>
    have stop := stopped run le
    rw [done] at stop
    contradiction
  | inr s => rfl

/-- Construct the actual witness requested by the segment simulation.
The target offset can differ from the source time. No extra reachability
hypothesis on the machine state at that offset is needed. -/
def advanceOfTime {len : Nat} (nonempty : 0 < len)
    (done : atTime (targetStepWithTerminal isAtomic trace terminal classify wm env)
      before len = .inr after)
    {relation : Spec.State .bits32 → StructuredWasmState σ → Prop} {next : Spec.State .bits32}
    (related : relation next after) (time : Nat) :
    SegmentAdvance (target := structuredTargetTraceMachineWithTerminal
      isAtomic trace world terminal classify wm env law) relation next time before := by
  let machine := targetStepWithTerminal isAtomic trace terminal classify wm env
  let path := fun k => atOffset machine before (k - time)
  have edges (k : Nat) (lo : time ≤ k) (hi : k < time + len) :
      machine k (path k) = .inr (path (k + 1)) := by
    have start := running_prefix (k := k - time) done (by omega)
    have finish := running_prefix (k := k + 1 - time) done (by omega)
    unfold path
    rw [show k + 1 - time = k - time + 1 by omega] at finish ⊢
    rw [atTime_succ, start] at finish
    exact success_at_time finish k
  refine ⟨⟨time, time + len, by omega, path, edges⟩, rfl, ?_, ?_⟩
  · change atOffset machine before (time - time) = before
    rw [Nat.sub_self]
    rfl
  · change relation next (atOffset machine before (time + len - time))
    have finish : atTime machine before len = .inr after := done
    simpa only [Nat.add_sub_cancel_left, atOffset, finish] using related

end FirTalos.HostedSteps
