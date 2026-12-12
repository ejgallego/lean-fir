import FirBlueprint.Targets.UnifiedScalarFlowReuse

/-! Predict the first failed allocation or increment without compiling.
Both positions are zero-based. The current count is still intact
when the attempt fails. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

open UnboxFrame.Entry (bytes)

inductive Prediction where
  | returned
  | space (round : Nat)
  | overflow (round step prior attempted : Nat)
  deriving Repr, BEq

def firstCount (start : Nat) : List Nat → Option (Nat × Nat × Nat)
  | [] => none
  | n :: ns =>
    if start + n < UInt32.size then
      (firstCount (start+n) ns).map fun (i, before, attempted) => (i+1, before, attempted)
    else some (0, start, start+n)

def forecastFrom (base : Nat) (x : BoxedScalar) (seen : Nat) : List (List Nat) → Prediction
  | [] => .returned
  | ns :: more =>
    if base + (seen+1) * bytes x ≤ wordModulus then
      match if x.kind = .uint64 then firstCount 1 ns else none with
      | none => forecastFrom base x (seen+1) more
      | some (i, before, attempted) => .overflow seen i before attempted
    else .space seen

theorem firstCount_spec (start : Nat) (room : start < UInt32.size) (ns : List Nat) :
    match firstCount start ns with
    | none => start + ns.sum < UInt32.size
    | some (i, before, attempted) =>
      ∃ paid n rest, ns = paid ++ n :: rest ∧ i = paid.length ∧
        before = start + paid.sum ∧ before < UInt32.size ∧
        attempted = before + n ∧ UInt32.size ≤ attempted := by
  induction ns generalizing start with
  | nil => exact room
  | cons h t ih =>
    rw [firstCount]
    by_cases safe : start + h < UInt32.size
    · rw [ite_eq_left safe]
      specialize ih (start+h) safe
      cases eq : firstCount (start+h) t with
      | none =>
        rw [eq] at ih
        simp only [Option.map_none, List.sum_cons]
        omega
      | some triple =>
        obtain ⟨i, before, attempted⟩ := triple
        rw [eq] at ih
        obtain ⟨paid, n, rest, rfl, rfl, was, ok, rfl, cross⟩ := ih
        exact ⟨h :: paid, n, rest, rfl, rfl, by rw [List.sum_cons]; omega, ok, rfl, cross⟩
    · rw [ite_eq_right safe]
      exact ⟨[], h, t, rfl, rfl, rfl, room, rfl, Nat.le_of_not_gt safe⟩

inductive Explains (base : Nat) : BoxedScalar → List (List Nat) → Prediction → Prop where
  | returned {x : BoxedScalar} {rounds : List (List Nat)} (room : base + rounds.length * bytes x ≤ wordModulus)
      (safe : x.kind ≠ .uint64 ∨ Fits rounds) : Explains base x rounds .returned
  | space {x : BoxedScalar} (safe : x.kind ≠ .uint64 ∨ Fits leading)
      (large : bytes x = 40) (room : base + leading.length * 40 ≤ wordModulus)
      (short : wordModulus < base + leading.length * 40 + 40) :
      Explains base x (leading ++ ns :: later) (.space leading.length)
  | overflow {a : UInt64} {paid : List Nat} (done : Fits leading) (room : 1 + paid.sum < UInt32.size)
      (bad : UInt32.size ≤ 1 + paid.sum + n)
      (space : base + (leading.length+1)*40 ≤ wordModulus) :
      Explains base (.uint64 a) (leading ++ (paid ++ n :: rest) :: later)
        (.overflow leading.length paid.length (1 + paid.sum) (1 + paid.sum + n))

private theorem forecast_aux (base : Nat) (x : BoxedScalar) (leading rounds : List (List Nat))
    (safe : x.kind ≠ .uint64 ∨ Fits leading)
    (room : base + leading.length * bytes x ≤ wordModulus) :
    Explains base x (leading ++ rounds) (forecastFrom base x leading.length rounds) := by
  induction rounds generalizing leading with
  | nil =>
    rw [List.append_nil, forecastFrom]
    exact .returned room safe
  | cons ns later ih =>
    rw [forecastFrom]
    by_cases next : base + (leading.length+1) * bytes x ≤ wordModulus
    · rw [ite_eq_left next]
      have go (pay : x.kind ≠ .uint64 ∨ 1 + ns.sum < UInt32.size) :
          Explains base x (leading ++ ns :: later) (forecastFrom base x (leading.length+1) later) := by
        have good : x.kind ≠ .uint64 ∨ Fits (leading ++ [ns]) := by
          by_cases tag : x.kind ≠ .uint64
          · exact .inl tag
          right
          intro t mem
          rcases List.mem_append.mp mem with m | m
          · exact (safe.resolve_left tag) t m
          · obtain rfl := List.mem_singleton.mp m
            exact pay.resolve_left tag
        have done := ih (leading ++ [ns]) good (by simpa using next)
        simpa using done
      by_cases large : x.kind = .uint64
      · rw [ite_eq_left large]
        have spec := firstCount_spec 1 (by decide) ns
        cases eq : firstCount 1 ns with
        | none =>
          rw [eq] at spec
          exact go (.inr spec)
        | some triple =>
          obtain ⟨i, before, attempted⟩ := triple
          rw [eq] at spec
          obtain ⟨paid, n, rest, rfl, rfl, rfl, ok, rfl, cross⟩ := spec
          have done := safe.resolve_left (by simp [large])
          cases x <;> try contradiction
          exact .overflow done ok cross next
      · rw [ite_eq_right large]
        exact go (.inl large)
    · rw [ite_eq_right next]
      have cost : bytes x = 40 := by
        rw [UnboxFrame.Entry.bytes_eq] at next ⊢
        split at next
        · simp at next
          rw [UnboxFrame.Entry.bytes_eq, ite_eq_left (by assumption)] at room
          simp at room
          omega
        · rename_i h; rw [ite_eq_right h]
      rw [cost] at next room
      exact .space safe cost room (by omega)


theorem forecastFrom_spec {base : Nat} (valid : base ≤ wordModulus)
    (x : BoxedScalar) (rounds : List (List Nat)) :
    Explains base x rounds (forecastFrom base x 0 rounds) :=
  forecast_aux base x [] rounds (.inr (by simp [Fits])) (by simpa)

abbrev forecast := forecastFrom heapBase

theorem forecast_spec (x : BoxedScalar) (rounds : List (List Nat)) :
    Explains heapBase x rounds (forecast x 0 rounds) :=
  forecastFrom_spec (by decide) x rounds

def Matches (x : BoxedScalar) (rounds : List (List Nat)) (gas : Nat) : Prediction → Prop
  | .returned =>
    ∃ last w, invoke? (program x.kind rounds) entry gas x =
        some (.Success [physicalOfLane x.lane] last) ∧
      last.host.failure? = none ∧ ConcreteRuntimeRel last.host.runtime w (after x {} rounds)
  | .space i =>
    ∃ last msg, invoke? (program x.kind rounds) entry gas x = some (.Trap last msg) ∧
      spacePost (after x {} (rounds.take i)) (heapBase + i*40) last msg
  | .overflow i _ before attempted =>
    ∃ last msg, invoke? (program x.kind rounds) entry gas x = some (.Trap last msg) ∧
      faultPost (held (after x {} (rounds.take i)) x (before-1)) attempted last msg

theorem forecast_correct {gas : Nat} {x : BoxedScalar} (allowed : Allowed x.kind)
    (rounds : List (List Nat)) (positive : 0 < gas) :
    Matches x rounds gas (forecast x 0 rounds) := by
  generalize eq : forecast x 0 rounds = pred
  have explanation := forecast_spec x rounds
  rw [eq] at explanation
  cases explanation with
  | returned room safe => exact returned x allowed _ positive room safe
  | space safe large room short =>
    simp only [Matches, List.take_left]
    exact exhausted allowed _ _ _ positive safe large room short
  | overflow done room bad space =>
    simp only [Matches, List.take_left, Nat.add_sub_cancel_left]
    exact trapped _ positive _ _ _ _ _ done room bad space

theorem forecast_returned {x : BoxedScalar} {rounds : List (List Nat)} :
    forecast x 0 rounds = .returned ↔
      (heapBase + rounds.length * bytes x ≤ wordModulus ∧ (x.kind ≠ .uint64 ∨ Fits rounds)) := by
  generalize eq : forecast x 0 rounds = pred
  have explanation := forecast_spec x rounds
  rw [eq] at explanation
  cases explanation with
  | returned room safe => exact ⟨fun _ => ⟨room, safe⟩, fun _ => rfl⟩
  | space safe large room short =>
    refine ⟨by intro h; contradiction, fun h => ?_⟩
    have le := h.1
    rw [large, List.length_append, List.length_cons] at le
    omega
  | overflow done room bad space =>
    refine ⟨by intro h; contradiction, fun h => ?_⟩
    have good := h.2.resolve_left (by simp [BoxedScalar.kind])
    have le := good _ (List.mem_append_right _ List.mem_cons_self)
    rw [List.sum_append, List.sum_cons] at le
    omega

theorem price_limit (x : BoxedScalar) (n : Nat) :
    heapBase + n * bytes x ≤ wordModulus ↔ bytes x = 0 ∨ n ≤ 107374156 := by
  rw [UnboxFrame.Entry.bytes_eq]
  unfold heapBase wordModulus
  split <;> simp
  omega

/-- All fuel, all admitted payloads, and all lists of rounds. Neither
execution nor available address space is an input to the criterion. -/
theorem invoke_success_iff {x : BoxedScalar} (allowed : Allowed x.kind)
    (rounds : List (List Nat)) (gas : Nat) :
    (∃ values last, invoke? (program x.kind rounds) entry gas x = some (.Success values last)) ↔
      0 < gas ∧ (bytes x = 0 ∨ rounds.length ≤ 107374156) ∧ (x.kind ≠ .uint64 ∨ Fits rounds) := by
  rw [← price_limit, ← forecast_returned]
  cases gas with
  | zero => simp [at_zero allowed]
  | succ k =>
    have ok := forecast_correct (gas := k+1) allowed rounds (Nat.succ_pos _)
    cases eq : forecast x 0 rounds <;> rw [eq] at ok
    · obtain ⟨last, w, ran, _⟩ := ok
      exact ⟨fun _ => ⟨Nat.succ_pos _, rfl⟩, fun _ => ⟨_, _, ran⟩⟩
    · obtain ⟨last, msg, ran, _⟩ := ok
      simp [ran]
    · obtain ⟨last, msg, ran, _⟩ := ok
      simp [ran]


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family
