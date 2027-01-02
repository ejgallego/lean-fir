module

public import Fir.LeanIR.SourceFuel

/-! Local safety and resource invariants on executable interpreter prefixes.
A predicate on the current state specifies which advances are safe and how
much they cost. No termination, exit, or body derivation is assumed.
Backend-independent infrastructure shared across 32-bit and 64-bit targets. -/

@[expose] public section

open Fir.LeanIR.Impure

namespace Fir.LeanIR.Impure.SourceSafety

/-- Only successful advances are charged. In particular a finite prefix
can meet the safety condition even if the runner runs out of fuel. -/
def SafeThrough (impl : ExternalImpl) (charge : MachineState → Nat → Prop) :
    Nat → MachineState → Nat → Prop
  | 0, _, _ => True
  | n + 1, s, available =>
      ∀ next, executeStep impl s = .next next →
        ∃ cost, charge s cost ∧ cost ≤ available ∧
          SafeThrough impl charge n next (available - cost)

variable {impl : ExternalImpl} {charge : MachineState → Nat → Prop}
  {fuel reserve : Nat} {s t : MachineState} {obs : Observation}

/-- An inductive invariant carrying a resource bound suffices at every
fuel level, including for a computation that never returns. -/
theorem SafeThrough.of_invariant {holds : MachineState → Nat → Prop}
    (init : holds s reserve)
    (step : ∀ {start next available}, holds start available →
      executeStep impl start = .next next →
      ∃ cost, charge start cost ∧ cost ≤ available ∧ holds next (available - cost)) :
    SafeThrough impl charge fuel s reserve := by
  induction fuel generalizing s reserve with
  | zero => trivial
  | succ n ih =>
    intro next advance
    obtain ⟨cost, ok, fits, after⟩ := step init advance
    exact ⟨cost, ok, fits, ih after⟩

/-- A successful runner result and an independently checked prefix. -/
structure GuardedRun (impl : ExternalImpl) (charge : MachineState → Nat → Prop)
    (obs : Observation) (fuel reserve : Nat) (s : MachineState) : Prop where
  done : run fuel impl s = .done obs
  success : ∃ v, obs.outcome = .returned v
  safe : SafeThrough impl charge fuel s reserve

namespace GuardedRun

theorem noFault (h : GuardedRun impl charge obs fuel reserve s)
    {waiting : MachineState} {fault : RuntimeFault}
    (fails : executeStep impl s = .done (observe waiting (.fault fault))) : False := by
  obtain ⟨v, returned⟩ := h.success
  have done := h.done
  cases fuel with
  | zero => contradiction
  | succ n =>
    rw [run, fails] at done
    cases done
    contradiction

theorem advance (h : GuardedRun impl charge obs fuel reserve s)
    (head : executeStep impl s = .next t) :
    ∃ n cost, fuel = n + 1 ∧ charge s cost ∧ cost ≤ reserve ∧
      GuardedRun impl charge obs n (reserve - cost) t := by
  obtain ⟨done, success, safe⟩ := h
  cases fuel with
  | zero => contradiction
  | succ n =>
    obtain ⟨cost, valid, fits, after⟩ := safe t head
    rw [run, head] at done
    exact ⟨n, cost, rfl, valid, fits, done, success, after⟩

theorem suffix {count} (h : GuardedRun impl charge obs fuel reserve s)
    (path : ExecSteps impl count s t) :
    ∃ n remaining, fuel = n + count ∧ remaining ≤ reserve ∧
      GuardedRun impl charge obs n remaining t := by
  induction path generalizing fuel reserve with
  | refl => exact ⟨fuel, reserve, rfl, Nat.le_refl _, h⟩
  | step head _ ih =>
    obtain ⟨n, cost, rfl, _, _, after⟩ := h.advance head
    obtain ⟨m, rest, eq, le, last⟩ := ih after
    exact ⟨m, rest, by omega, by omega, last⟩

/-- A known nonempty execution and its first advance agree on the
state at which the remainder starts. -/
theorem afterFirst {count} {first : MachineState}
    (h : GuardedRun impl charge obs fuel reserve s)
    (head : executeStep impl first = .next s)
    (path : ExecSteps impl (count + 1) first t) :
    ∃ n remaining, fuel = n + count ∧ remaining ≤ reserve ∧
      GuardedRun impl charge obs n remaining t := by
  cases path with
  | step step tail =>
    cases ExecResult.next.inj (step.symm.trans head)
    exact h.suffix tail

end GuardedRun
end Fir.LeanIR.Impure.SourceSafety
