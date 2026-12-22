import FirTalos.Correctness.StructuredWasmAdequacy
import FirBlueprint.Targets.ScalarRouting.Paths

/-!
# Determinism and saved callers

The witnesses for atomic evaluation may use different budgets. Fuel
monotonicity identifies their results. Both finite and infinite activations
use the frame property for each structured step with a successor.
-/

namespace FirTalos.Correctness
variable {α : Type} {m : Wasm.Module} {h : Wasm.HostEnv α}

private theorem sameFallthrough {s t u : Wasm.Store α} {l l₁ l₂ : Wasm.Locals}
    {i : Wasm.Instruction} {a b : Nat}
    (x : Wasm.execOne a m s l i h = .Fallthrough t l₁)
    (y : Wasm.execOne b m s l i h = .Fallthrough u l₂) :
    t = u ∧ l₁ = l₂ := by
  have eq : Wasm.execOne a m s l i h = Wasm.execOne b m s l i h := by
    rcases Nat.le_total a b with le|le
    · exact (Wasm.execOne_fuel_mono le (by rw [x]; simp)).symm
    · exact Wasm.execOne_fuel_mono le (by rw [y]; simp)
  cases x.symm.trans (eq.trans y)
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1350000 in
theorem structured_unique {s t u : StructuredWasmState α}
    (x : StructuredWasmStep m h s t) (y : StructuredWasmStep m h s u) : t = u := by
  cases x
  case enterIffThen | enterIffElse =>
    generalize hL : Wasm.Locals.mk _ _ _ = L at y
    cases y <;> simp_all [IsEmittedAtomicInstruction]
  all_goals cases y
  all_goals first | rfl | contradiction | skip
  case atomic.atomic ha _ _ _ _ hb =>
    obtain ⟨rfl, rfl⟩ := sameFallthrough ha hb
    rfl
  case importedCall.importedCall ha _ _ _ _ _ hb =>
    obtain ⟨rfl, rfl⟩ := sameFallthrough ha hb
    rfl
  all_goals simp_all

theorem FinitePath.structured_eq {s t u : StructuredWasmState α} {n : Nat}
    (first : FinitePath (StructuredWasmStep m h) n s t)
    (second : FinitePath (StructuredWasmStep m h) n s u) : t = u := by
  induction first with
  | refl => cases second; rfl
  | cons head _ ih =>
    cases second with
    | cons other tail =>
      cases structured_unique head other
      exact ih tail

/-- Every finite prefix can be continued to the *same* terminal state,
including prefixes whose last state is already the halt. -/
theorem FinitePath.toHalt {s t : StructuredWasmState α} {st vs n}
    (arrived : FinitePath (StructuredWasmStep m h) n s t)
    (done : FiniteReaches (StructuredWasmStep m h) s ⟨st, .halted vs, []⟩) :
    FiniteReaches (StructuredWasmStep m h) t ⟨st, .halted vs, []⟩ := by
  induction arrived with
  | refl => exact done
  | cons head path ih =>
    obtain ⟨_, total⟩ := done
    cases total with
    | refl => cases head
    | cons first rest =>
      cases structured_unique head first
      exact ih ⟨_, rest⟩

theorem InfiniteTrajectory.structured_no_halt
    (path : InfiniteTrajectory (StructuredWasmStep m h)) {n : Nat}
    {s : Wasm.Store α} {vs : List Wasm.Value} :
    ¬ FinitePath (StructuredWasmStep m h) n (path.state 0) ⟨s, .halted vs, []⟩ := by
  intro halts
  have endEq := (path.finitePath_prefix n).structured_eq halts
  have more := path.step_next n
  rw [endEq] at more
  cases more

/-- Putting callers underneath does not affect an internal transition.
Halting at an empty stack would be a counterexample. A successor
transition rules it out. -/
theorem StructuredWasmStep.under {s t u : StructuredWasmState α}
    (head : StructuredWasmStep m h s t) (next : StructuredWasmStep m h t u)
    (base : List StructuredWasmFrame) :
    StructuredWasmStep m h {s with frames := s.frames ++ base}
      {t with frames := t.frames ++ base} := by
  cases head with
  | atomic a b => exact .atomic a b
  | importedCall a b => exact .importedCall a b
  | enterCall a b => exact .enterCall a b
  | enterBlock => exact .enterBlock
  | enterLoop => exact .enterLoop
  | enterIffThen a => exact .enterIffThen a
  | enterIffElse => exact .enterIffElse
  | leaveLabel => exact .leaveLabel
  | leaveLoop => exact .leaveLoop
  | leaveCall => exact .leaveCall
  | beginBreak => exact .beginBreak
  | breakLabelZero => exact .breakLabelZero
  | breakLabelSucc => exact .breakLabelSucc
  | breakLoopZero => exact .breakLoopZero
  | breakLoopSucc => exact .breakLoopSucc
  | beginReturn => exact .beginReturn
  | returnLabel => exact .returnLabel
  | returnLoop => exact .returnLoop
  | returnCall => exact .returnCall
  | haltReturn | haltFallthrough => cases next

/-- Extend a whole prefix over suspended callers. A next step at
the endpoint ensures that the prefix has not yet halted. -/
theorem FinitePath.withCallers {s t u : StructuredWasmState α} {n}
    (path : FinitePath (StructuredWasmStep m h) n s t)
    (next : StructuredWasmStep m h t u) (base : List StructuredWasmFrame) :
    FinitePath (StructuredWasmStep m h) n {s with frames := s.frames ++ base}
      {t with frames := t.frames ++ base} ∧
    ∀ {q} {mid : StructuredWasmState α}, q ≤ n →
      FinitePath (StructuredWasmStep m h) q {s with frames := s.frames ++ base} mid →
      base <:+ mid.frames := by
  induction path with
  | refl =>
    refine ⟨.refl _, fun le steps => ?_⟩
    cases Nat.eq_zero_of_le_zero le
    cases steps
    exact ⟨_, rfl⟩
  | @cons s r n t head rest ih =>
    have more : ∃ v, StructuredWasmStep m h r v := by
      cases rest with
      | refl => exact ⟨_, next⟩
      | cons first _ => exact ⟨_, first⟩
    obtain ⟨_, follows⟩ := more
    obtain ⟨lifted, holds⟩ := ih next
    have first := head.under follows base
    refine ⟨.cons first lifted, fun le steps => ?_⟩
    cases steps with
    | refl => exact ⟨_, rfl⟩
    | cons actual tail =>
      cases structured_unique actual first
      exact holds (by omega) tail

/-- If the same activation runs forever by itself, the execution
with callers is identical at every target step above the saved stack.
No agreement of two source-to-target schedules is required. -/
theorem InfiniteTrajectory.withCallers
    (outer inner : InfiniteTrajectory (StructuredWasmStep m h)) {i}
    (alone : inner.state 0 = {outer.state i with frames := []}) (n : Nat) :
    outer.state (i+n) =
      {inner.state n with frames := (inner.state n).frames ++ (outer.state i).frames} := by
  induction n with
  | zero => rw [alone]; rfl
  | succ n ih =>
    have actual := outer.step_next (i+n)
    rw [ih] at actual
    exact structured_unique actual
      ((inner.step_next n).under (inner.step_next (n+1)) _)

end FirTalos.Correctness
