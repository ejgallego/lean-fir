module

public import FirTalos.TailCallRefinement

/-!
# Runs that differ in silent steps

The first machine may take more steps than the second. `Matched` says that each
step of the second machine is a few steps of the first, and that the store does
not change before the last of them. Then both machines have the same runs.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.SilentRuns

open Wasm FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.TailCallRefinement
open Fir.Compiler

variable {σ E Q : Type}

abbrev Step (σ E Q : Type) := Nat → StructuredWasmState σ →
  Sum (Behavior E Q ExhaustionWitness) (StructuredWasmState σ)

/-- `R t a b`: the first machine is in `a` at time `t`, and `b` is the matching
state of the second machine, which does not look at its time. -/
structure Matched (first second : Step σ E Q) (start : StructuredWasmState σ)
    (Ends : Behavior E Q ExhaustionWitness → Behavior E Q ExhaustionWitness → Prop)
    (R : Nat → StructuredWasmState σ → StructuredWasmState σ → Prop) : Prop where
  here : ∀ {t a b}, R t a b → atTime first start t = .inr a ∧ b.store = a.store
  next : ∀ {t a b}, R t a b → ∃ k u, atTime first start (t + k) = .inr u ∧
    (∀ j, j ≤ k → ∃ v, atTime first start (t + j) = .inr v ∧ v.store = b.store) ∧
    ((∃ c, first (t + k) u = .inl c ∧ ∀ n, ∃ d, second n b = .inl d ∧ Ends d c) ∨
      ∃ u' b', first (t + k) u = .inr u' ∧ (∀ n, second n b = .inr b') ∧ R (t + k + 1) u' b')

variable {first second : Step σ E Q} {start start' : StructuredWasmState σ}
  {Ends : Behavior E Q ExhaustionWitness → Behavior E Q ExhaustionWitness → Prop}
  {R : Nat → StructuredWasmState σ → StructuredWasmState σ → Prop}

/-- Both machines end, and the ends match. -/
def BothEnd (first second : Step σ E Q) (start start' : StructuredWasmState σ)
    (Ends : Behavior E Q ExhaustionWitness → Behavior E Q ExhaustionWitness → Prop) : Prop :=
  ∃ n k c d, atTime first start n = .inl c ∧ atTime second start' k = .inl d ∧ Ends d c

/-- Neither ends. State `n` of the second machine shows what the first shows from
time `at_ n` to time `at_ (n + 1)`. -/
structure BothRun (first second : Step σ E Q) (start start' : StructuredWasmState σ)
    (r s : Nat → StructuredWasmState σ) (at_ : Nat → Nat) : Prop where
  first : Path first start r
  second : Path second start' s
  zero : at_ 0 = 0
  up : ∀ n, at_ n < at_ (n + 1)
  same : ∀ n j, at_ n ≤ j → j < at_ (n + 1) → (r j).store = (s n).store

theorem path_of_atTime {step : Step σ E Q} {a : StructuredWasmState σ} {r : Nat → StructuredWasmState σ}
    (h : ∀ n, atTime step a n = .inr (r n)) : Path step a r where
  start := (Sum.inr.inj ((atTime_zero step a).symm.trans (h 0))).symm
  follows n := by
    have := h (n + 1)
    rwa [atTime_succ, h n] at this

theorem atTime_path {step : Step σ E Q} {a : StructuredWasmState σ} {r : Nat → StructuredWasmState σ}
    (p : Path step a r) (n : Nat) : atTime step a n = .inr (r n) := by
  induction n with
  | zero => rw [atTime_zero, p.start]
  | succ n ih => rw [atTime_succ, ih]; exact p.follows n

theorem Matched.dichotomy (M : Matched first second start Ends R) (init : R 0 start start') :
    BothEnd first second start start' Ends ∨ ∃ r s at_, BothRun first second start start' r s at_ := by
  classical
  by_cases ends : BothEnd first second start start' Ends
  · exact .inl ends
  refine .inr ?_
  let P (n : Nat) (p : Nat × StructuredWasmState σ × StructuredWasmState σ) : Prop :=
    R p.1 p.2.1 p.2.2 ∧ atTime second start' n = .inr p.2.2
  have step : ∀ n p, P n p → ∃ q, P (n + 1) q ∧ p.1 < q.1 ∧
      ∀ j, p.1 ≤ j → j < q.1 → ∃ v, atTime first start j = .inr v ∧ v.store = p.2.2.store := by
    rintro n ⟨t, a, b⟩ ⟨rel, now⟩
    obtain ⟨k, u, atU, quiet, stop | ⟨u', b', goes, goes', rel'⟩⟩ := M.next rel
    · obtain ⟨c, c1, c2⟩ := stop
      obtain ⟨d, d1, d2⟩ := c2 n
      refine absurd ⟨t + k + 1, n + 1, c, d, ?_, ?_, d2⟩ ends
      · rw [atTime_succ, atU]; exact c1
      · rw [atTime_succ, now]; exact d1
    · refine ⟨(t + k + 1, u', b'), ⟨rel', ?_⟩, by dsimp only; omega, fun j lo hi => ?_⟩
      · rw [atTime_succ, now]; exact goes' n
      · dsimp only at lo hi
        obtain ⟨v, v1, v2⟩ := quiet (j - t) (by omega)
        rw [show t + (j - t) = j by omega] at v1
        exact ⟨v, v1, v2⟩
  let seq : (n : Nat) → { p // P n p } := fun n =>
    Nat.rec ⟨(0, start, start'), init, rfl⟩
      (fun n p => ⟨Classical.choose (step n p.1 p.2), (Classical.choose_spec (step n p.1 p.2)).1⟩) n
  have up : ∀ n, (seq n).1.1 < (seq (n + 1)).1.1 := fun n =>
    (Classical.choose_spec (step n (seq n).1 (seq n).2)).2.1
  have quiet : ∀ n j, (seq n).1.1 ≤ j → j < (seq (n + 1)).1.1 →
      ∃ v, atTime first start j = .inr v ∧ v.store = (seq n).1.2.2.store := fun n =>
    (Classical.choose_spec (step n (seq n).1 (seq n).2)).2.2
  have find : ∀ j, ∃ n, (seq n).1.1 ≤ j ∧ j < (seq (n + 1)).1.1 := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.le_refl _, up 0⟩
    | succ j ih =>
      obtain ⟨n, lo, hi⟩ := ih
      by_cases h : j + 1 < (seq (n + 1)).1.1
      · exact ⟨n, by omega, h⟩
      · exact ⟨n + 1, by omega, by have := up (n + 1); omega⟩
  have live : ∀ j, ∃ v, atTime first start j = .inr v := fun j => by
    obtain ⟨n, lo, hi⟩ := find j
    obtain ⟨v, h, _⟩ := quiet n j lo hi
    exact ⟨v, h⟩
  choose r hr using live
  refine ⟨r, fun n => (seq n).1.2.2, fun n => (seq n).1.1, path_of_atTime hr,
    path_of_atTime fun n => (seq n).2.2, rfl, up, fun n j lo hi => ?_⟩
  obtain ⟨v, h, eq⟩ := quiet n j lo hi
  rw [← Sum.inr.inj (h.symm.trans (hr j))] at *
  exact eq

namespace BothRun

variable {r s : Nat → StructuredWasmState σ} {at_ : Nat → Nat}

theorem ge (B : BothRun first second start start' r s at_) (n : Nat) : n ≤ at_ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := B.up n; omega

theorem mono (B : BothRun first second start start' r s at_) {n k : Nat} (h : n ≤ k) : at_ n ≤ at_ k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (B.up _))

theorem find (B : BothRun first second start start' r s at_) (j : Nat) :
    ∃ n, at_ n ≤ j ∧ j < at_ (n + 1) := by
  induction j with
  | zero => exact ⟨0, by rw [B.zero], Nat.lt_of_le_of_lt (Nat.zero_le _) (B.up 0)⟩
  | succ j ih =>
    obtain ⟨n, lo, hi⟩ := ih
    by_cases h : j + 1 < at_ (n + 1)
    · exact ⟨n, by omega, h⟩
    · exact ⟨n + 1, by omega, by have := B.up (n + 1); omega⟩

theorem here (B : BothRun first second start start' r s at_) (n : Nat) : (r (at_ n)).store = (s n).store :=
  B.same n _ (Nat.le_refl _) (B.up n)

theorem outcome (B : BothRun first second start start' r s at_) (trace : Store σ → Array E) (world : Store σ → Nat)
    (b : Behavior E Q ExhaustionWitness) :
    TraceOutcome (fun x => trace x.store) (fun x => world x.store) s b ↔
      TraceOutcome (fun x => trace x.store) (fun x => world x.store) r b := by
  cases b with
  | terminates _ _ _ | definedFail _ _ _ | goesWrong _ | exhausted _ _ _ => exact Iff.rfl
  | silentDiverges tr w =>
    constructor
    · rintro ⟨cut, h⟩
      refine ⟨at_ cut, fun j hj => ?_⟩
      obtain ⟨n, lo, hi⟩ := B.find j
      have : cut ≤ n := by
        by_cases g : cut ≤ n
        · exact g
        · have := B.mono (show n + 1 ≤ cut by omega); omega
      simpa only [B.same n j lo hi] using h n this
    · rintro ⟨cut, h⟩
      refine ⟨cut, fun n hn => ?_⟩
      simpa only [B.here n] using h (at_ n) (Nat.le_trans hn (B.ge n))
  | reacts events =>
    constructor
    · rintro ⟨agree, grow⟩
      refine ⟨fun j i hi => ?_, fun i => ?_⟩
      · obtain ⟨n, lo, up⟩ := B.find j
        dsimp only at hi ⊢
        rw [B.same n j lo up] at hi ⊢
        exact agree n i hi
      · obtain ⟨n, hn⟩ := grow i
        exact ⟨at_ n, by simpa only [B.here n] using hn⟩
    · rintro ⟨agree, grow⟩
      refine ⟨fun n i hi => ?_, fun i => ?_⟩
      · dsimp only at hi ⊢
        rw [← B.here n] at hi ⊢
        exact agree _ i hi
      · obtain ⟨j, hj⟩ := grow i
        obtain ⟨n, lo, up⟩ := B.find j
        exact ⟨n, by simpa only [B.same n j lo up] using hj⟩

theorem runs (B : BothRun first second start start' r s at_) (trace : Store σ → Array E) (world : Store σ → Nat)
    (b : Behavior E Q ExhaustionWitness) :
    TraceRuns second (fun x => trace x.store) (fun x => world x.store) start' b ↔
      TraceRuns first (fun x => trace x.store) (fun x => world x.store) start b := by
  constructor
  · intro h
    cases h with
    | @finite n _ fin => rw [atTime_path B.second n] at fin; cases fin
    | @infinite states _ p out =>
      have : states = s := funext fun n => Sum.inr.inj ((atTime_path p n).symm.trans (atTime_path B.second n))
      subst this
      exact .infinite B.first ((B.outcome trace world b).mp out)
  · intro h
    cases h with
    | @finite n _ fin => rw [atTime_path B.first n] at fin; cases fin
    | @infinite states _ p out =>
      have : states = r := funext fun n => Sum.inr.inj ((atTime_path p n).symm.trans (atTime_path B.first n))
      subst this
      exact .infinite B.second ((B.outcome trace world b).mpr out)

end BothRun

theorem atTime_end {step : Step σ E Q} {a : StructuredWasmState σ} {n : Nat} {c : Behavior E Q ExhaustionWitness}
    (h : atTime step a n = .inl c) (k : Nat) : atTime step a (n + k) = .inl c := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, atTime_succ, ih]

/-- A run that ends has one behavior. -/
theorem runs_end {step : Step σ E Q} {a : StructuredWasmState σ} {n : Nat} {c b : Behavior E Q ExhaustionWitness}
    {trace : StructuredWasmState σ → Array E} {world : StructuredWasmState σ → Nat}
    (h : atTime step a n = .inl c) (run : TraceRuns step trace world a b) : b = c := by
  cases run with
  | @finite k _ fin =>
    have h1 := atTime_end h k
    have h2 := atTime_end fin n
    rw [Nat.add_comm] at h2
    exact Sum.inl.inj (h2.symm.trans h1)
  | infinite p _ => rw [atTime_path p n] at h; cases h

/-- Both machines have the same runs, up to `Ends` when they end. -/
theorem Matched.runs (M : Matched first second start Ends R) (init : R 0 start start')
    (refl : ∀ b, Ends b b) (trace : Store σ → Array E) (world : Store σ → Nat) :
    (∀ b, TraceRuns second (fun x => trace x.store) (fun x => world x.store) start' b →
      ∃ c, TraceRuns first (fun x => trace x.store) (fun x => world x.store) start c ∧ Ends b c) ∧
    (∀ c, TraceRuns first (fun x => trace x.store) (fun x => world x.store) start c →
      ∃ b, TraceRuns second (fun x => trace x.store) (fun x => world x.store) start' b ∧ Ends b c) := by
  obtain ⟨n, k, c, d, hc, hd, m⟩ | ⟨r, s, at_, B⟩ := M.dichotomy init
  · refine ⟨fun b run => ⟨c, .finite hc, ?_⟩, fun b run => ⟨d, .finite hd, ?_⟩⟩
    · rw [runs_end hd run]; exact m
    · rw [runs_end hc run]; exact m
  · exact ⟨fun b run => ⟨b, (B.runs trace world b).mp run, refl b⟩,
      fun c run => ⟨c, (B.runs trace world c).mpr run, refl c⟩⟩

end FirTalos.SilentRuns
