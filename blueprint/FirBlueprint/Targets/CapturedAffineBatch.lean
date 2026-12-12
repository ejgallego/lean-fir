import FirBlueprint.Targets.CapturedAffineCall

/-! A sequence of different inputs sharing one compiled affine module.
Retain all successfully decoded answers, including the prefix of a batch
that fails. The numerical prediction does not construct the store. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.NatFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch

abbrev Args := Nat × Nat

inductive Stop where
  | done (cursor events : Nat)
  | input (error : ConcreteError)
  | fuel
  | trap (cursor requested events : Nat)
  deriving Repr, BEq

abbrev Report := List Nat × Stop

def prepend (answer : Nat) (rest : Report) : Report := (answer :: rest.1, rest.2)

def run? (m : Wasm.Module) (idx : Nat) (env : Wasm.HostEnv Host) (gas : Nat) :
    Wasm.Store Host → List Args → Option Report
  | st, [] => some ([], .done st.host.runtime.heap.heapCursor st.host.runtime.trace.size)
  | st, (a, b) :: pairs =>
    match callAt m idx env st gas a b with
    | .error e => some ([], .input e)
    | .ok .OutOfFuel => some ([], .fuel)
    | .ok (.Success values last) => do
      let answer ← decodeResult? last values
      return prepend answer (← run? m idx env gas last pairs)
    | .ok (.Trap last _) => do
      let some (.runtime (.target (.memory (.addressSpaceExhausted endAt)))) :=
        last.host.failure? | none
      return ([], .trap last.host.runtime.heap.heapCursor endAt last.host.runtime.trace.size)
    | _ => none

def evaluate? (program : Fir.LeanIR.ImpureProgram) (gas : Nat)
    (pairs : List Args) : Option Report := do
  let c ← (checkUnifiedCompilation program).toOption
  let idx ← c.target.wasmModule.findExport (``sourceAffineNat).toString
  run? c.target.wasmModule idx c.hosts.env gas
    (initialStore c.symbolic c.target.wasmModule unifiedProvider) pairs

def predict (gas : Nat) : Nat → Nat → List Args → Report
  | cursor, events, [] => ([], .done cursor events)
  | cursor, events, (a, b) :: pairs =>
    let base := cursor + inputBytes a b
    if wordModulus < base then ([], .input (inputError cursor a b))
    else if gas = 0 then ([], .fuel)
    else match firstUnpaid base (Multi.plan.demands a b) with
      | some (atCursor, n) =>
        ([], .trap atCursor (atCursor + naturalAllocationBytes n) (events + paidBeforeFailure base a b))
      | none =>
        prepend (sourceAffineNat a b) (predict gas (cursor + totalBytes a b) (events + 3) pairs)

def cost : List Args → Nat
  | [] => 0
  | (a, b) :: pairs => totalBytes a b + cost pairs

def answers (pairs : List Args) : List Nat :=
  pairs.map (fun p => sourceAffineNat p.1 p.2)

theorem fits {cursor a b : Nat} (valid : cursor + inputBytes a b ≤ wordModulus) :
    firstUnpaid (cursor + inputBytes a b) (Multi.plan.demands a b) = none ↔
      cursor + totalBytes a b ≤ wordModulus := by
  rw [Multi.plan.fits _ _ _ valid]
  have h := plan_eq a b
  rw [Formula.required, inputEnd] at h
  unfold inputBytes
  omega

theorem paid_prefix {gas cursor : Nat} {pairs : List Args} (positive : 0 < gas)
    (room : cursor + cost pairs ≤ wordModulus) (events : Nat) (rest : List Args) :
    predict gas cursor events (pairs ++ rest) =
      let tail := predict gas (cursor + cost pairs) (events + 3 * pairs.length) rest
      (answers pairs ++ tail.1, tail.2) := by
  induction pairs generalizing cursor events with
  | nil => simp [answers, cost]
  | cons p pairs ih =>
    obtain ⟨a, b⟩ := p
    have le : inputBytes a b ≤ totalBytes a b := Nat.le_add_right ..
    rw [cost] at room
    have valid : cursor + inputBytes a b ≤ wordModulus := by omega
    rw [List.cons_append, predict]
    simp only [ite_eq_right (Nat.not_lt.mpr valid), ite_eq_right (Nat.ne_of_gt positive),
      (fits valid).mpr (by omega)]
    rw [ih (by omega)]
    simp only [answers, List.map_cons, prepend, List.cons_append, cost, List.length_cons,
      Nat.add_assoc, show 3 * (pairs.length + 1) = 3 + 3 * pairs.length by omega]

theorem complete {cursor : Nat} (valid : cursor ≤ wordModulus)
    (gas events : Nat) (pairs : List Args) :
    (∃ endAt count, (predict gas cursor events pairs).2 = .done endAt count) ↔
      (pairs = [] ∨ 0 < gas) ∧ cursor + cost pairs ≤ wordModulus := by
  induction pairs generalizing cursor events with
  | nil => simp [predict, cost, valid]
  | cons p pairs ih =>
    obtain ⟨a, b⟩ := p
    have le : inputBytes a b ≤ totalBytes a b := Nat.le_add_right ..
    rw [predict, cost]
    dsimp only
    split
    · simp; omega
    split
    · simp_all
    rename_i validInput positive
    have validBase := Nat.le_of_not_gt validInput
    cases scan : firstUnpaid (cursor + inputBytes a b) (Multi.plan.demands a b) with
    | none =>
      have room := (fits validBase).mp scan
      simp only [prepend, ih room]
      simp [show 0 < gas by omega, Nat.add_assoc]
    | some fault =>
      obtain ⟨_, _⟩ := fault
      have short : ¬ cursor + totalBytes a b ≤ wordModulus := by
        intro h
        rw [(fits validBase).mpr h] at scan
        contradiction
      simp
      omega


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch
