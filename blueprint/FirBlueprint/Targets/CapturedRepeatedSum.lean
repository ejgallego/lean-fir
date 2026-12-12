import FirBlueprint.Targets.CapturedSumPrediction

/-! Repeated invocations of the very same sum export. The caller keeps
the original list word and the store returned by the previous call.
The module is compiled once and the input is encoded once. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open private TemporaryNat.argument from FirBlueprint.Targets.CapturedRealAlgorithms
open private weakenEncodedNatList from FirBlueprint.Targets.CapturedListEncoding

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

open SumMachine NaturalHost

/-- Run once, then run `more` further times, stopping at the first
failure. Every call starts with the same per-call nesting allowance. -/
def repeatRun (m : Wasm.Module) (idx : Nat) (env : Wasm.HostEnv Host) (word : Word32)
    (gas : Nat) : Nat → Wasm.Store Host → Wasm.Result Host
  | 0, st => Wasm.run gas m idx st [physicalOfLane (.word32 word)] env
  | more+1, st =>
    match Wasm.run gas m idx st [physicalOfLane (.word32 word)] env with
    | .Success _ last => repeatRun m idx env word gas more last
    | failed => failed

def repeat? (program : Fir.LeanIR.ImpureProgram) (entry : Name)
    (gas more : Nat) (xs : List Nat) : Option (Wasm.Result Host) := do
  let c ← (checkUnifiedCompilation program).toOption
  let (st, word) ← encode? (initialStore c.symbolic c.target.wasmModule unifiedProvider) xs
  let i ← c.target.wasmModule.findExport entry.toString
  return repeatRun c.target.wasmModule i c.hosts.env word gas more st

variable {m : Wasm.Module} {env : Wasm.HostEnv Host} {rt : RuntimeState}
  {w : RefinementWitness} {st : Wasm.Store Host} {input : Value} {word : Word32}
  {xs : List Nat} {gas : Nat}

private theorem nextCall (layout : Layout true m env) (imports : SumImports m env)
    (state : Ready rt w st) (list : EncodedNatList rt input xs)
    (operand : ValueRel w .tobject (.word32 word) input)
    (depthOk : 3 * xs.length + 2 ≤ gas)
    (fits : st.host.runtime.heap.heapCursor + sumBytes xs ≤ wordModulus) :
    ∃ values last rt' w',
      Wasm.run gas m 6 st [physicalOfLane (.word32 word)] env = .Success values last ∧
      Ready rt' w' last ∧ EncodedNatList rt' input xs ∧
      ValueRel w' .tobject (.word32 word) input ∧
      decodeResult? last values = some xs.sum ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + sumBytes xs ∧
      last.host.runtime.trace.size = st.host.runtime.trace.size + xs.length := by
  rcases outcome layout imports state list operand with
    ⟨after, next, last, ans, _, ran, ext, ready, growth, tmp, val, used, events⟩ |
    ⟨_, _, _, failed⟩
  · have step := Wasm.run_fuel_mono depthOk (by rw [ran]; intro h; contradiction)
    refine ⟨_, last, after, next, step.trans ran, ready, ?_, operand.witnessExtension ext,
      ?_, used, events⟩
    · exact weakenEncodedNatList growth state.related.heap.locationsBeforeNext list
    · exact decodedResult (TemporaryNat.argument tmp)
        ⟨_, _, ready.related, ready.clean, .word32 val, rfl⟩
  · exact False.elim (Nat.not_lt.mpr fits failed.short)

/-- The completed calls preserve the original list. Tail releases,
large intermediate naturals and trace growth are all accounted for. -/
theorem reuse (layout : Layout true m env) (imports : SumImports m env)
    (state : Ready rt w st) (list : EncodedNatList rt input xs)
    (operand : ValueRel w .tobject (.word32 word) input)
    (depthOk : 3 * xs.length + 2 ≤ gas) (k : Nat)
    (fits : st.host.runtime.heap.heapCursor + k * sumBytes xs ≤ wordModulus) :
    ∃ next rt' w',
      Ready rt' w' next ∧ EncodedNatList rt' input xs ∧
      ValueRel w' .tobject (.word32 word) input ∧
      next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + k * sumBytes xs ∧
      next.host.runtime.trace.size = st.host.runtime.trace.size + k * xs.length ∧
      ∀ more, repeatRun m 6 env word gas (k + more) st = repeatRun m 6 env word gas more next := by
  induction k generalizing rt w st with
  | zero =>
    exact ⟨st, rt, w, state, list, operand, by simp, by simp, fun more => by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at fits
    obtain ⟨_, mid, _, _, ran, ready, kept, arg, _, used, events⟩ :=
      nextCall layout imports state list operand depthOk (by omega)
    obtain ⟨next, rt', w', final, preserved, val, cost, count, rest⟩ :=
      ih ready kept arg (by omega)
    refine ⟨next, rt', w', final, preserved, val, ?_, ?_, fun more => ?_⟩
    · rw [Nat.succ_mul, cost, used]; omega
    · rw [Nat.succ_mul, count, events]; omega
    · rw [Nat.succ_add, repeatRun, ran]
      exact rest more

private theorem paidRuns (layout : Layout true m env) (imports : SumImports m env)
    (state : Ready rt w st) (list : EncodedNatList rt input xs)
    (operand : ValueRel w .tobject (.word32 word) input)
    (depthOk : 3 * xs.length + 2 ≤ gas) (more : Nat)
    (fits : st.host.runtime.heap.heapCursor + (more + 1) * sumBytes xs ≤ wordModulus) :
    ∃ values last, repeatRun m 6 env word gas more st = .Success values last ∧
      decodeResult? last values = some xs.sum ∧
      last.host.runtime.heap.heapCursor =
        st.host.runtime.heap.heapCursor + (more + 1) * sumBytes xs ∧
      last.host.runtime.trace.size = st.host.runtime.trace.size + (more + 1) * xs.length := by
  rw [Nat.succ_mul] at fits
  obtain ⟨mid, _, _, ready, kept, repr, paid, progress, same⟩ :=
    reuse layout imports state list operand depthOk more (by omega)
  obtain ⟨values, last, _, _, ran, _, _, _, decoded, used, events⟩ :=
    nextCall layout imports ready kept repr depthOk (by omega)
  refine ⟨values, last, (same 0).trans ran, decoded, ?_, ?_⟩
  · rw [Nat.succ_mul, used, paid, Nat.add_assoc]
  · rw [Nat.succ_mul, events, progress, Nat.add_assoc]

/-- At the first call with inadequate remaining room, the concrete
trap follows exactly the completed invocations and the paid suffix
of the current one. Further invocations do not occur. -/
theorem firstUnpaidCall (layout : Layout true m env) (imports : SumImports m env)
    (state : Ready rt w st) (list : EncodedNatList rt input xs)
    (operand : ValueRel w .tobject (.word32 word) input)
    (depthOk : 3 * xs.length + 2 ≤ gas) (k : Nat)
    (fits : st.host.runtime.heap.heapCursor + k * sumBytes xs ≤ wordModulus)
    (short : wordModulus < st.host.runtime.heap.heapCursor + (k+1) * sumBytes xs) :
    ∃ last msg, FailedAt (st.host.runtime.heap.heapCursor + k * sumBytes xs) xs last
          (st.host.runtime.trace.size + k * xs.length) ∧
      ∀ more, repeatRun m 6 env word gas (k + more) st = .Trap last msg := by
  obtain ⟨mid, _, _, ready, kept, repr, paid, progress, same⟩ :=
    reuse layout imports state list operand depthOk k fits
  rcases outcome layout imports ready kept repr with
    ⟨_, _, _, _, _, _, _, after, _, _, _, used, _⟩ | ⟨last, msg, ran, failed⟩
  · have := after.budget.endWithinAddressSpace
    rw [Nat.succ_mul] at short
    omega
  · rw [paid, progress] at failed
    refine ⟨last, msg, failed, fun more => ?_⟩
    have trap := (Wasm.run_fuel_mono depthOk (by rw [ran]; intro h; contradiction)).trans ran
    rw [same]
    cases more <;> rw [repeatRun, trap]

open private imageEmpty from FirBlueprint.Targets.CapturedSumBoundary

/-- Count whole successful calls before the first failure. Only use
the quotient when a positive charge actually exceeds remaining space. -/
def completed (xs : List Nat) : Nat :=
  (wordModulus - (heapBase + bytes xs)) / sumBytes xs

private theorem capacity {more : Nat} (room : heapBase + bytes xs ≤ wordModulus)
    (unpaid : wordModulus < heapBase + bytes xs + (more+1) * sumBytes xs) :
    completed xs ≤ more ∧
    heapBase + bytes xs + completed xs * sumBytes xs ≤ wordModulus ∧
    wordModulus < heapBase + bytes xs + (completed xs + 1) * sumBytes xs := by
  have pos : 0 < sumBytes xs := by
    by_contra zero
    rw [show sumBytes xs = 0 by omega, Nat.mul_zero] at unpaid
    omega
  have le : completed xs < more + 1 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have last : completed xs * sumBytes xs ≤ wordModulus - (heapBase + bytes xs) :=
    Nat.div_mul_le_self ..
  have first : wordModulus - (heapBase + bytes xs) < (completed xs + 1) * sumBytes xs :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  omega

theorem repeated {more : Nat} (room : heapBase + bytes xs ≤ wordModulus)
    (enough : 3 * xs.length + 2 ≤ gas) :
    let run := repeat? capturedListSum ``sourceListSum gas more xs
    let base := heapBase + bytes xs
    let cost := sumBytes xs
    let k := completed xs
    if base + (more+1) * cost ≤ wordModulus then
      ∃ last values, run = some (.Success values last) ∧ decodeResult? last values = some xs.sum ∧
        last.host.runtime.heap.heapCursor = base + (more+1) * cost ∧
        last.host.runtime.trace.size = (more+1) * xs.length
    else
      k ≤ more ∧ ∃ last msg, run = some (.Trap last msg) ∧
        FailedAt (base + k * cost) xs last (k * xs.length) := by
  obtain ⟨sym, target, hosts, compiled, _⟩ := Captures.sumExport
  obtain ⟨st, word, w, encoded, state, repr⟩ :=
    encode sym target.wasmModule xs (reserve := 0) (by simpa using room)
  have current := (cursor encoded).1
  have empty := state.related.trace.size.trans (imageEmpty xs)
  have fixture := (image_encoded xs).2
  obtain ⟨index, layout, imports⟩ := sumLayout compiled
  have ready : Ready _ w st :=
    ⟨state.related, state.clear, state.installed, state.tables.descriptors, state.budget⟩
  have check : checkUnifiedCompilation capturedListSum = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, compiled.1, compiled.2.2.1, compiled.2.2.2,
      Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  simp only [repeat?, check, Except.toOption, Bind.bind, Option.bind_some, encoded, index]
  split
  · rename_i fits
    obtain ⟨values, last, ran, decoded, used, events⟩ :=
      paidRuns layout imports ready fixture repr enough more (by rwa [current])
    rw [current] at used
    rw [empty, Nat.zero_add] at events
    exact ⟨last, values, congrArg some ran, decoded, used, events⟩
  · rename_i short
    obtain ⟨bound, fits, missed⟩ := capacity room (Nat.lt_of_not_ge short)
    obtain ⟨last, msg, failed, raw⟩ :=
      firstUnpaidCall layout imports ready fixture repr enough (completed xs)
        (by rwa [current]) (by rwa [current])
    rw [current, empty, Nat.zero_add] at failed
    have ran := raw (more - completed xs)
    rw [Nat.add_sub_of_le bound] at ran
    exact ⟨bound, last, msg, congrArg some ran, failed⟩

private theorem noSuccess {more : Nat} {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    (initial : invoke? program entry gas xs = none ∨
      invoke? program entry gas xs = some .OutOfFuel) :
    repeat? program entry gas more xs = invoke? program entry gas xs := by
  cases compiled : (checkUnifiedCompilation program).toOption with
  | none => simp [invoke?, repeat?, compiled]
  | some c =>
    cases encoded : encode? (initialStore c.symbolic c.target.wasmModule unifiedProvider) xs with
    | none => simp [invoke?, repeat?, compiled, encoded]
    | some pair =>
      obtain ⟨st, word⟩ := pair
      cases idx : c.target.wasmModule.findExport entry.toString with
      | none => simp [invoke?, repeat?, compiled, encoded, idx]
      | some i =>
        simp [invoke?, repeat?, compiled, encoded, idx] at initial ⊢
        cases more <;> simp [repeatRun, initial]

/-- At every repetition count, count the input once and each call's
partial sums once. Fuel is a maximum over calls, not a sum. -/
theorem repeated_iff (xs : List Nat) (gas more answer : Nat) :
    (∃ values last, repeat? capturedListSum ``sourceListSum gas more xs = some (.Success values last) ∧
        decodeResult? last values = some answer) ↔
      heapBase + bytes xs + (more+1) * sumBytes xs ≤ wordModulus ∧
        3 * xs.length + 2 ≤ gas ∧ answer = sourceListSum xs := by
  by_cases room : heapBase + bytes xs ≤ wordModulus
  · by_cases enough : 3 * xs.length + 2 ≤ gas
    · have h := repeated (more := more) room enough
      dsimp only at h
      split at h
      · rename_i fits
        obtain ⟨last, values, raw, decoded, _⟩ := h
        simp [raw, decoded, fits, enough, listSum_eq, eq_comm]
      · rename_i outside
        obtain ⟨_, last, msg, raw, _⟩ := h
        simp [raw, outside]
    · have out : invoke? capturedListSum ``sourceListSum gas xs = some .OutOfFuel := by
        rcases sumOutcome room with ⟨_, _, _, _, _, _, raw⟩ | ⟨_, _, _, raw⟩ <;>
          rw [raw, ite_eq_right enough]
      rw [noSuccess (more := more) (.inr out)]
      simp [out, enough]
  · have missing := noRoom (Nat.lt_of_not_ge room) capturedListSum ``sourceListSum gas
    rw [noSuccess (more := more) (.inl missing)]
    simp [missing]
    omega


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
