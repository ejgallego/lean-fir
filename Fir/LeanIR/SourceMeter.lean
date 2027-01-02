module

public import Fir.LeanIR.SourceSafety

/-! A single executable pass over source steps computes the allocation
charge and checks the local policy. The returned state on exhaustion can be
used to resume the computation without re-running earlier inspections.
Backend-independent infrastructure shared across 32-bit and 64-bit targets. -/

@[expose] public section

open Fir.LeanIR.Impure
open Fir.LeanIR.Impure.SourceSafety

namespace Fir.LeanIR.Impure.SourceMeter

abbrev Meter := MachineState → Option Nat

/-- No charge is collected on a terminal inspection. A rejected advance
is distinguished from exhaustion and from an interpreter fault. -/
def measure (impl : ExternalImpl) (meter : Meter) :
    Nat → MachineState → Option (RunResult × Nat)
  | 0, s => some (.outOfFuel s, 0)
  | fuel + 1, s =>
    match executeStep impl s with
    | .done obs => some (.done obs, 0)
    | .next next => do
      let cost ← meter s
      let (out, rest) ← measure impl meter fuel next
      return (out, cost + rest)

variable {impl : ExternalImpl} {meter : Meter} {charge : MachineState → Nat → Prop}
  {fuel reserve used : Nat} {s : MachineState} {out : RunResult}

/-- The meter inspects only advances. It need not accept a faulting
operation or assign any charge to an already terminal state. -/
def Exact (impl : ExternalImpl) (meter : Meter) (charge : MachineState → Nat → Prop) : Prop :=
  ∀ {s next cost}, executeStep impl s = .next next → (meter s = some cost ↔ charge s cost)

/-- Metering preserves even an exhausted run's entire residual state. -/
theorem run_eq (measured : measure impl meter fuel s = some (out, used)) :
    run fuel impl s = out := by
  induction fuel generalizing s used out with
  | zero =>
    simp [measure] at measured
    exact measured.1
  | succ fuel ih =>
    rw [measure] at measured
    rw [run]
    cases step : executeStep impl s with
    | done obs =>
      simp [step] at measured
      exact measured.1
    | next next =>
      cases cost : meter s with
      | none => simp [step, cost] at measured
      | some amount =>
        cases rest : measure impl meter fuel next with
        | none => simp [step, cost, rest] at measured
        | some result =>
          obtain ⟨observed, bytes⟩ := result
          simp [step, cost, rest] at measured
          exact (ih rest).trans measured.1

/-- The measured charge is the least reserve making the whole inspected
prefix safe. This equivalence includes unsuccessful and unfinished runs. -/
theorem safe_iff (exactMeter : Exact impl meter charge) :
    SafeThrough impl charge fuel s reserve ↔
      ∃ cost ≤ reserve, measure impl meter fuel s = some (run fuel impl s, cost) := by
  induction fuel generalizing s reserve with
  | zero => simp [SafeThrough, measure, run]
  | succ fuel ih =>
    rw [SafeThrough, measure, run]
    cases step : executeStep impl s with
    | done obs => simp
    | next next =>
      simp only [ExecResult.next.injEq, forall_eq']
      constructor
      · rintro ⟨cost, valid, fits, rest⟩
        obtain ⟨tail, room, measured⟩ := ih.mp rest
        exact ⟨cost + tail, by omega, by simp [(exactMeter step).mpr valid, measured]⟩
      · rintro ⟨used, fits, measured⟩
        cases charged : meter s with
        | none => simp [charged] at measured
        | some cost =>
          cases tail : measure impl meter fuel next with
          | none => simp [charged, tail] at measured
          | some result =>
            obtain ⟨out, amount⟩ := result
            simp [charged, tail] at measured
            obtain ⟨rfl, rfl⟩ := measured
            exact ⟨cost, (exactMeter step).mp charged, by omega,
              ih.mpr ⟨amount, by omega, tail⟩⟩

theorem sufficient_iff (exactMeter : Exact impl meter charge)
    (measured : measure impl meter fuel s = some (out, used)) :
    SafeThrough impl charge fuel s reserve ↔ used ≤ reserve := by
  rw [safe_iff exactMeter, run_eq measured, measured]
  simp

/-- An exhausted prefix and the residual computation compose by addition
of both fuel and charges, even if the second run is exhausted too. -/
theorem resume {first more : Nat} {next : MachineState}
    (initial : measure impl meter first s = some (.outOfFuel next, used)) :
    measure impl meter (first + more) s =
      (measure impl meter more next).map (fun r => (r.1, used + r.2)) := by
  induction first generalizing s used with
  | zero =>
    simp [measure] at initial
    obtain ⟨rfl, rfl⟩ := initial
    simp
  | succ first ih =>
    rw [Nat.succ_add, measure]
    rw [measure] at initial
    cases step : executeStep impl s with
    | done => simp [step] at initial
    | next t =>
      cases cost : meter s with
      | none => simp [step, cost] at initial
      | some amount =>
        cases rest : measure impl meter first t with
        | none => simp [step, cost, rest] at initial
        | some result =>
          obtain ⟨out, bytes⟩ := result
          simp [step, cost, rest] at initial
          obtain ⟨rfl, rfl⟩ := initial
          simp only [ih rest]
          cases suffix : measure impl meter more next <;> simp [Nat.add_assoc]

/-- The sum of local charges along an executable path. The number of
advances and the total charge compose independently. -/
inductive ChargedSteps (impl : ExternalImpl) (charge : MachineState → Nat → Prop) :
    Nat → Nat → MachineState → MachineState → Prop where
  | refl (s : MachineState) : ChargedSteps impl charge 0 0 s s
  | step (advance : executeStep impl first = .next second)
      (paid : charge first cost)
      (rest : ChargedSteps impl charge count tail second last) :
      ChargedSteps impl charge (count + 1) (cost + tail) first last

namespace ChargedSteps

variable {n m a b : Nat} {t u : MachineState}

theorem execSteps (h : ChargedSteps impl charge n a s t) : ExecSteps impl n s t := by
  induction h with
  | refl => exact .refl _
  | step advance _ _ ih => exact .step advance ih

theorem trans (first : ChargedSteps impl charge n a s t)
    (second : ChargedSteps impl charge m b t u) : ChargedSteps impl charge (n + m) (a + b) s u := by
  induction first with
  | refl => simpa
  | step advance paid _ ih =>
    rw [Nat.succ_add, Nat.add_assoc]
    exact .step advance paid (ih second)

/-- The runner cannot finish before it has consumed any known prefix. -/
theorem count_lt_of_done {obs} (steps : ChargedSteps impl charge n a s t)
    (done : run fuel impl s = .done obs) : n < fuel := by
  induction steps generalizing fuel with
  | refl => cases fuel <;> first | contradiction | exact Nat.zero_lt_succ _
  | step advance _ _ ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      rw [run, advance] at done
      exact Nat.succ_lt_succ (ih done)

/-- Each shorter inspection bound reaches a prefix at no greater charge. -/
theorem take (steps : ChargedSteps impl charge n a s t) (short : fuel ≤ n) :
    ∃ middle cost, ChargedSteps impl charge fuel cost s middle ∧ cost ≤ a := by
  induction steps generalizing fuel with
  | refl =>
    have : fuel = 0 := by omega
    subst fuel
    exact ⟨_, _, .refl _, Nat.le_refl _⟩
  | step advance paid _ ih =>
    cases fuel with
    | zero => exact ⟨_, _, .refl _, Nat.zero_le _⟩
    | succ k =>
      obtain ⟨middle, cost, path, le⟩ := ih (fuel := k) (by omega)
      exact ⟨middle, _, .step advance paid path, Nat.add_le_add_left le _⟩

theorem measured (steps : ChargedSteps impl charge n a s t)
    (exactMeter : Exact impl meter charge) :
    measure impl meter n s = some (.outOfFuel t, a) := by
  induction steps with
  | refl => rfl
  | step advance paid _ ih =>
    rw [measure, advance]
    simp [(exactMeter advance).mpr paid, ih]

theorem finished {obs} (steps : ChargedSteps impl charge n a s t)
    (exactMeter : Exact impl meter charge) (terminal : executeStep impl t = .done obs)
    (enough : n < fuel) :
    measure impl meter fuel s = some (.done obs, a) := by
  rw [show fuel = n + ((fuel - (n + 1)) + 1) by omega, resume (steps.measured exactMeter)]
  simp [measure, terminal]

end ChargedSteps

end Fir.LeanIR.Impure.SourceMeter
