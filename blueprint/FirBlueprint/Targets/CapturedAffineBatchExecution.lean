import FirBlueprint.Targets.CapturedAffinePressure
import FirBlueprint.Targets.CapturedAffineSuccess

/-! Connect cumulative allocation and event counts to the sequence of
real calls with one compiled module, one host environment and one heap. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.NatFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch

open NaturalHost AffineMachine

variable {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
  {m : Wasm.Module} {env : Wasm.HostEnv Host} {a b gas : Nat}

private theorem step (layout : Layout m env) (state : Ready rt w st) (positive : 0 < gas)
    (room : st.host.runtime.heap.heapCursor + totalBytes a b ≤ wordModulus) :
    ∃ last values rt' w', callAt m 3 env st gas a b = .ok (.Success values last) ∧
      Ready rt' w' last ∧ decodeResult? last values = some (sourceAffineNat a b) ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + totalBytes a b ∧
      last.host.runtime.trace.size = st.host.runtime.trace.size + 3 := by
  have cost : totalBytes a b = inputBytes a b + affineBytes a b := rfl
  rw [cost, ← Nat.add_assoc] at room
  obtain ⟨_, _, _, _, _, _, _, made, ready, _, _, argA, argB, left, right, used, events⟩ :=
    marshalAt_ok state (Nat.le_of_add_right_le room)
  obtain ⟨_, _, _, _, _, ran, _, post, _, _, _, cursor, count, decoded⟩ :=
    successful_execution layout ready argA argB left right (by rwa [used])
  rw [callAt_depth layout made, ite_eq_right (Nat.ne_of_gt positive), ran]
  refine ⟨_, _, _, _, rfl, post, decoded, ?_, ?_⟩
  · rw [cursor, used, cost, Nat.add_assoc]
  · rw [count, events]

private theorem execute (layout : Layout m env)
    (state : Ready rt w st) (pairs : List Args) :
    run? m 3 env gas st pairs =
      some (predict gas st.host.runtime.heap.heapCursor st.host.runtime.trace.size pairs) := by
  induction pairs generalizing st rt w with
  | nil => rfl
  | cons p pairs ih =>
    obtain ⟨a, b⟩ := p
    rw [run?, predict]
    dsimp only
    split_ifs with noRoom zero
    · rw [callAt_error state noRoom]
    · rw [zero, callAt_zero layout state (Nat.le_of_not_gt noRoom)]
    have room := Nat.le_of_not_gt noRoom
    by_cases paid : st.host.runtime.heap.heapCursor + totalBytes a b ≤ wordModulus
    · obtain ⟨last, values, _, _, ran, ready, decoded, cost, events⟩ :=
        step layout state (Nat.pos_of_ne_zero zero) paid
      rw [ran, (fits room).mpr paid]
      simp only [decoded, Bind.bind, Option.bind_some, ih ready, cost, events]
      rfl
    · obtain ⟨last, msg, ⟨count, n, failure, _, _, fault⟩, raw⟩ :=
        callAt_trap layout state room (Nat.lt_of_not_ge paid)
      rw [raw, ite_eq_right zero, failure]
      simp only [fault, count]
      rfl

/-- The arithmetic predictor agrees with the actual runner, including
the results preceding the first marshal failure, trap or depth failure. -/
theorem evaluate_eq (gas : Nat) (pairs : List Args) :
    evaluate? capturedAffineNat gas pairs = some (predict gas heapBase 0 pairs) := by
  obtain ⟨sym, target, hosts, compiled, _⟩ := arbitrary
  have layout := capturedAffineLayout compiled
  have check : checkUnifiedCompilation capturedAffineNat = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, compiled.1, compiled.2.2.1, compiled.2.2.2,
      Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  have state := UnifiedFragment.fresh sym target.wasmModule (reserve := 0) (by decide)
  have ready : Ready _ _ _ :=
    ⟨state.related, state.clear, state.installed, state.tables.descriptors, state.budget⟩
  simp only [evaluate?, check, Except.toOption, Bind.bind, Option.bind_some, layout.exportIndex]
  exact execute layout ready pairs

theorem done_iff (gas : Nat) (pairs : List Args) (vs : List Nat) (cursor events : Nat) :
    evaluate? capturedAffineNat gas pairs = some (vs, .done cursor events) ↔
      (pairs = [] ∨ 0 < gas) ∧ heapBase + cost pairs ≤ wordModulus ∧
      vs = answers pairs ∧ cursor = heapBase + cost pairs ∧ events = 3 * pairs.length := by
  rw [evaluate_eq, Option.some.injEq]
  have finish (can : pairs = [] ∨ 0 < gas) (room : heapBase + cost pairs ≤ wordModulus) :
      predict gas heapBase 0 pairs = (answers pairs, .done (heapBase + cost pairs) (3 * pairs.length)) := by
    rcases can with rfl | pos
    · rfl
    · simpa [predict] using paid_prefix pos room 0 []
  constructor
  · intro eq
    obtain ⟨can, room⟩ := (complete (by decide : heapBase ≤ wordModulus) gas 0 pairs).mp
      ⟨cursor, events, by rw [eq]⟩
    rw [finish can room] at eq
    cases eq
    exact ⟨can, room, rfl, rfl, rfl⟩
  · rintro ⟨can, room, rfl, rfl, rfl⟩
    exact finish can room

theorem crossing_run (n k : Nat) (phase : k ≤ 2) (count : n + k = 107374156) :
    evaluate? capturedAffineNat 1 (List.replicate n filler ++ [crossing]) =
      some (List.replicate n 2147483649, .trap 4294967264 4294967304 (3 * n + k)) := by
  rw [evaluate_eq, crossing_prediction n k phase count]

theorem marshal_run (n : Nat) (count : n = 107374156) :
    evaluate? capturedAffineNat 1 (List.replicate n filler ++ [(2147483648, 0)]) =
      some (List.replicate n 2147483649, .input (.target (.addressSpaceExhausted 4294967304))) := by
  rw [evaluate_eq, marshal_prediction n count]


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch
