import FirBlueprint.Targets.CapturedAffineFailure
import FirBlueprint.Targets.CapturedAffineMachine

/-! Exact success and trap boundary of the actual captured affine export. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.NatFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

open AffineMachine NaturalHost

theorem Prefix.trap {m env st l r last msg}
    (layout : Layout m env) (prefixRun : Prefix st l r last msg) :
    Wasm.run 1 m 3 st [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] env =
      .Trap last msg := by
  cases prefixRun with
  | first fault => exact trapAtFirstAddition layout fault
  | second first lit fault => exact trapAtSecondAddition layout first lit fault
  | third first lit second fault => exact trapAtThirdAddition layout first lit second fault

/-- After successful marshalling, lack of space in the body yields
the same trap at every positive nesting allowance. -/
theorem affineTrap {a b : Nat} (room : inputEnd a b ≤ wordModulus)
    (short : wordModulus < heapBase + totalBytes a b) :
    ∃ last msg, FailedAt (inputEnd a b) a b last ∧
      ∀ gas, invoke? capturedAffineNat gas a b =
        some (if gas = 0 then .OutOfFuel else .Trap last msg) := by
  obtain ⟨sym, target, hosts, compiled, _⟩ := arbitrary
  unfold inputEnd at room
  unfold totalBytes at short
  obtain ⟨_, heap, l, r, w, first, second, current, left, right, state, ax, argB⟩ :=
    marshalPair sym target.wasmModule a b 0 (by omega)
  have ready : Ready _ w _ :=
    ⟨state.related, state.clear, state.installed, state.tables.descriptors, state.budget⟩
  have layout := capturedAffineLayout compiled
  obtain ⟨last, msg, prefixRun, fault⟩ := prefix_of_short ready ax argB left right
    (by change wordModulus < heap.heapCursor + affineBytes a b; omega)
  have position : heap.heapCursor = inputEnd a b := current
  refine ⟨last, msg, ?_, fun gas => ?_⟩
  · rw [← position]
    exact fault
  · rw [invoke_eq compiled first second layout.exportIndex gas, prefixRun.trap layout]

theorem evaluateNat_eq_some (gas a b answer : Nat) :
    evaluateNat? capturedAffineNat gas a b = some answer ↔
      0 < gas ∧ heapBase + totalBytes a b ≤ wordModulus ∧ answer = sourceAffineNat a b := by
  by_cases room : heapBase + totalBytes a b ≤ wordModulus
  · rw [evaluateNat_eq gas a b room]
    cases gas <;> simp [room, eq_comm]
  rw [projection]
  by_cases inputs : inputEnd a b ≤ wordModulus
  · obtain ⟨_, _, _, raw⟩ := affineTrap inputs (Nat.lt_of_not_ge room)
    cases gas <;> simp [raw, room]
  · have noCall : invoke? capturedAffineNat gas a b = none := by
      simpa using mt (invoke_iff gas a b).mp inputs
    simp [noCall, room]

/-- All pairs below the chosen corner run precisely when the
corner itself fits and the module has positive fuel. -/
theorem rectangle (gas x y : Nat) :
    (∀ a ≤ x, ∀ b ≤ y, evaluateNat? capturedAffineNat gas a b = some (sourceAffineNat a b)) ↔
      0 < gas ∧ heapBase + totalBytes x y ≤ wordModulus := by
  constructor
  · intro all
    obtain ⟨depth, room, _⟩ := (evaluateNat_eq_some ..).mp (all x le_rfl y le_rfl)
    exact ⟨depth, room⟩
  · rintro ⟨depth, room⟩ a l b r
    rw [plan_eq] at room
    exact (evaluateNat_eq_some ..).mpr
      ⟨depth, by rw [plan_eq]; exact (Multi.plan.monotone l r).trans room, rfl⟩

theorem square (gas limit : Nat) :
    (∀ a ≤ limit, ∀ b ≤ limit, evaluateNat? capturedAffineNat gas a b =
      some (sourceAffineNat a b)) ↔ 0 < gas ∧ (naturalLimbs limit).length ≤ 107374152 := by
  rw [rectangle, diagonal]

/-- At the next width the two inputs and first two additions fit.
The final request exceeds the address limit by at least eight bytes. -/
theorem firstOverflow {a : Nat} (width : (naturalLimbs a).length = 107374153) :
    ∃ last msg, (∀ gas > 0, invoke? capturedAffineNat gas a a = some (.Trap last msg)) ∧
      last.host.runtime.trace.size = 2 ∧
      last.host.runtime.heap.heapCursor = Multi.beforeLast a a ∧
      last.host.failure? = some (.runtime (.target (.memory
        (.addressSpaceExhausted (heapBase + totalBytes a a))))) ∧
      wordModulus + 8 ≤ heapBase + totalBytes a a := by
  obtain ⟨paid, missed, first⟩ := Multi.firstOver width
  rw [← plan_eq] at missed
  have room : inputEnd a a ≤ wordModulus := by unfold Multi.beforeLast at paid; omega
  obtain ⟨last, msg, ⟨events, n, failure, _, _, fault⟩, raw⟩ := affineTrap room (by omega)
  rw [first] at failure
  obtain ⟨cursor, value⟩ := Prod.mk.inj (Option.some.inj failure)
  rw [← cursor, ← value, ← Multi.required, ← plan_eq] at fault
  refine ⟨last, msg, fun gas positive => ?_, ?_, cursor.symm, fault, missed⟩
  · rw [raw, ite_eq_right (by omega)]
  · unfold Multi.beforeLast at paid
    rw [events, paidBeforeFailure]
    simp only [ite_eq_right (Nat.not_lt.mpr paid), ite_eq_right (show ¬wordModulus <
      inputEnd a a + naturalAllocationBytes (a + a) by omega)]


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
