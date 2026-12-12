import FirBlueprint.Targets.CapturedSumExecution
import FirBlueprint.Targets.CapturedListExecutable

/-! Exact success criterion for the recursive sum from a fresh module.
A missing input cannot start the call. If only a suffix promotion is
unaffordable, the generated function traps at the first such addition. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

open SumMachine NaturalHost

open private TemporaryNat.argument from FirBlueprint.Targets.CapturedRealAlgorithms

private theorem imageEmpty (xs : List Nat) : (image xs).1.trace.size = 0 := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    change (literal (image xs).1 (.nat n)).1.trace.size = 0
    simp only [literal]
    split <;> exact ih

/-- At the exact depth the result records the successful prefix of additions.
No trace event is emitted for a rejected allocation or a release. -/
theorem sumOutcome {xs : List Nat} (room : heapBase + bytes xs ≤ wordModulus) :
    (∃ (last : Wasm.Store Host) (values : List Wasm.Value), last.host.runtime.heap.heapCursor = heapBase + bytes xs + sumBytes xs ∧
      last.host.runtime.heap.heapCursor ≤ wordModulus ∧ last.host.runtime.trace.size = xs.length ∧
      decodeResult? last values = some xs.sum ∧
      ∀ gas, invoke? capturedListSum ``sourceListSum gas xs =
        some (if 3 * xs.length + 2 ≤ gas then .Success values last else .OutOfFuel)) ∨
    (∃ last msg, FailedAt (heapBase + bytes xs) xs last ∧
      ∀ gas, invoke? capturedListSum ``sourceListSum gas xs =
        some (if 3 * xs.length + 2 ≤ gas then .Trap last msg else .OutOfFuel)) := by
  obtain ⟨sym, target, hosts, compiled, _⟩ := Captures.sumExport
  obtain ⟨st, word, w, encoded, state, repr⟩ :=
    encode sym target.wasmModule xs (reserve := 0) (by simpa using room)
  have current := (cursor encoded).1
  have empty := state.related.trace.size.trans (imageEmpty xs)
  have fixture := (image_encoded xs).2
  obtain ⟨index, layout, imports⟩ := sumLayout compiled
  have ready : Ready _ w st :=
    ⟨state.related, state.clear, state.installed, state.tables.descriptors, state.budget⟩
  have raw {result} (run : Wasm.run (3 * xs.length + 2) target.wasmModule 6 st
      [physicalOfLane (.word32 word)] hosts.env = result) (done : result ≠ .OutOfFuel)
      (gas : Nat) : invoke? capturedListSum ``sourceListSum gas xs =
      some (if 3 * xs.length + 2 ≤ gas then result else .OutOfFuel) := by
    have check : checkUnifiedCompilation capturedListSum = .ok ⟨sym, target, hosts⟩ := by
      simp [checkUnifiedCompilation, compiled.1, compiled.2.2.1, compiled.2.2.2,
        Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
    simp only [invoke?, check, Except.toOption, Bind.bind, Option.bind_some, encoded, index]
    split
    · rename_i le
      rw [Wasm.run_fuel_mono le (run ▸ done), run]
      rfl
    · rw [(depth layout state.related state.clear fixture repr gas).mpr (by omega)]
      rfl
  rcases outcome layout imports ready fixture repr with
    ⟨_, _, last, _, _, ran, _, returned, _, temp, obj, used, events⟩ |
    ⟨last, msg, failed, failure⟩
  · rw [empty, Nat.zero_add] at events
    rw [current] at used
    refine .inl ⟨last, _, used, returned.budget.endWithinAddressSpace, events, ?_,
      raw ran (by intro h; contradiction)⟩
    exact decodedResult (TemporaryNat.argument temp)
      ⟨_, _, returned.related, returned.clean, .word32 obj, rfl⟩
  · rw [current, empty] at failure
    exact .inr ⟨last, msg, failure, raw failed (by intro h; contradiction)⟩

theorem sumTrap {xs : List Nat}
    (room : heapBase + bytes xs ≤ wordModulus)
    (unpaid : wordModulus < heapBase + (bytes xs + sumBytes xs)) :
    ∃ last msg, FailedAt (heapBase + bytes xs) xs last ∧
      ∀ gas, invoke? capturedListSum ``sourceListSum gas xs =
        some (if 3 * xs.length + 2 ≤ gas then .Trap last msg else .OutOfFuel) := by
  rcases sumOutcome room with ⟨_, _, used, bound, _⟩ | trapped
  · omega
  · exact trapped

theorem sum_eq_some {xs : List Nat} (gas answer : Nat) :
    evaluate? capturedListSum ``sourceListSum gas xs = some answer ↔
      heapBase + (bytes xs + sumBytes xs) ≤ wordModulus ∧ 3 * xs.length + 2 ≤ gas ∧
        answer = sourceListSum xs := by
  by_cases room : heapBase + (bytes xs + sumBytes xs) ≤ wordModulus
  · rw [(sum room).result, listSum_eq, and_iff_right room]
    split <;> simp_all [eq_comm]
  · by_cases input : heapBase + bytes xs ≤ wordModulus
    · obtain ⟨_, _, _, run⟩ := sumTrap input (Nat.lt_of_not_ge room)
      by_cases enough : 3 * xs.length + 2 ≤ gas <;> simp [room, evaluate?, run, enough]
    · simp [room, evaluate?, noRoom (Nat.lt_of_not_ge input)]

open private worst from FirBlueprint.Targets.CapturedListCost

/-- Uniform correctness at a fixed length has independent sharp
requirements on address space and nesting depth. -/
theorem sum_all_iff (n gas : Nat) :
    (∀ xs : List Nat, Words xs → xs.length = n →
      evaluate? capturedListSum ``sourceListSum gas xs = some (sourceListSum xs)) ↔
      n ≤ 33554424 ∧ 3 * n + 2 ≤ gas := by
  constructor
  · intro all
    constructor
    · apply (uniform_iff n).mp
      exact fun xs small len => ((sum_eq_some (xs := xs) _ _).mp (all xs small len)).1
    · obtain ⟨small, _, _⟩ := worst n
      have enough := ((sum_eq_some (xs := List.replicate n 4294967295) _ _).mp
        (all _ small (List.length_replicate ..))).2.1
      simpa only [List.length_replicate] using enough
  · rintro ⟨bound, gas⟩ xs small rfl
    exact (sum_eq_some (xs := xs) _ _).mpr ⟨sum_fits small bound, gas, rfl⟩

/-- For the first failing all-maximum input, encoding succeeds.
There are 32 bytes left when the fourth element (index three in source
order) requests 40. Prove this without materializing the list. -/
theorem firstOverflow (xs : List Nat)
    (shape : xs = List.replicate 33554425 4294967295) :
    ∃ last msg, invoke? capturedListSum ``sourceListSum 100663277 xs = some (.Trap last msg) ∧
      last.host.runtime.heap.heapCursor = 4294967264 ∧
      last.host.failure? = some (exhausted 4294967264) ∧
      failedIndex (heapBase + bytes xs) xs = 3 := by
  have info : Words xs ∧ bytes xs = 88 * 33554425 ∧ promotedSums xs = 33554425 := by
    rw [shape]
    exact worst _
  obtain ⟨small, input, count⟩ := info
  have len : xs.length = 33554425 := by rw [shape, List.length_replicate]
  have room : heapBase + bytes xs ≤ wordModulus := by rw [input]; decide
  have cost := sum_eq small room
  rw [count] at cost
  have short : wordModulus < heapBase + (bytes xs + sumBytes xs) := by
    rw [input, cost]
    decide
  obtain ⟨last, msg, failed, run⟩ := sumTrap room short
  have promotion := failed.promotion (sum_tagged small room)
  have cur := promotion.cursor (sum_tagged small room)
  rw [input] at cur
  have exactCursor : last.host.runtime.heap.heapCursor = 4294967264 := cur
  refine ⟨last, msg, ?_, exactCursor, ?_, ?_⟩
  · rw [run, len, ite_eq_left (by decide)]
  · simpa only [exactCursor] using promotion.1.2.2
  · rw [failedIndex, input, cost]
    decide


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
