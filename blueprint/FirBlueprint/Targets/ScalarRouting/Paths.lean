import FirTalos.Correctness.WeakSimulation

/-!
# Infinite paths for ranked weak simulation

A weak simulation chooses a finite target segment per source step.
We concatenate the choices before taking their limit. Choosing arbitrary
finite runs for each source prefix could lose earlier matches when the
target is nondeterministic. A strictly decreasing rank on empty segments
makes the concatenation infinite.
-/

namespace FirTalos.Correctness

universe u uState uObservation vState vObservation

/-- An infinite execution trajectory for a transition relation: a sequence of
states in which every adjacent pair is connected by one transition. -/
structure InfiniteTrajectory {α : Type u} (step : α → α → Prop) where
  state : Nat → α
  step_next : ∀ n : Nat, step (state n) (state (n + 1))

namespace InfiniteTrajectory

/-- Any `k`-step window `[i, i + k]` along an infinite trajectory yields an
exact-length `FinitePath`. -/
theorem finitePath_segment
    {α : Type u} {step : α → α → Prop}
    (traj : InfiniteTrajectory step) (i k : Nat) :
    FinitePath step k (traj.state i) (traj.state (i + k)) := by
  induction k generalizing i with
  | zero => exact .refl (traj.state i)
  | succ k ih =>
      have h : i + Nat.succ k = (i + 1) + k :=
        (Nat.add_succ i k).trans (Nat.succ_add i k).symm
      rw [h]
      exact .cons (traj.step_next i) (ih (i + 1))

/-- Every `n`-step prefix of an infinite trajectory yields an exact-length
`FinitePath` from `traj.state 0` to `traj.state n`. -/
theorem finitePath_prefix
    {α : Type u} {step : α → α → Prop}
    (traj : InfiniteTrajectory step) (n : Nat) :
    FinitePath step n (traj.state 0) (traj.state n) := by
  have h := traj.finitePath_segment 0 n
  rw [Nat.zero_add] at h
  exact h

end InfiniteTrajectory

/-- A finite prefix has a value at every index up to and including its
endpoint. No condition is placed on the padding after the endpoint. -/
private structure PrefixPath {α : Type u} (step : α → α → Prop) where
  length : Nat
  state : Nat → α
  valid : ∀ i, i < length → step (state i) (state (i + 1))

namespace PrefixPath

variable {α : Type u} {step : α → α → Prop}

private def Extends (a b : PrefixPath step) : Prop :=
  a.length ≤ b.length ∧ ∀ i, i ≤ a.length → b.state i = a.state i

private theorem Extends.trans {a b c : PrefixPath step} (ab : a.Extends b) (bc : b.Extends c) :
    a.Extends c :=
  ⟨Nat.le_trans ab.1 bc.1, fun i le =>
    (bc.2 i (Nat.le_trans le ab.1)).trans (ab.2 i le)⟩

private theorem append {n start last} (tail : FinitePath step n start last)
    (a : PrefixPath step) (atEnd : a.state a.length = start) :
    ∃ b, a.Extends b ∧ b.length = a.length + n ∧ b.state b.length = last := by
  induction tail generalizing a with
  | refl => exact ⟨a, ⟨Nat.le_refl _, fun _ _ => rfl⟩, rfl, atEnd⟩
  | @cons _ middle _ _ first _ ih =>
    subst_vars
    let b : PrefixPath step :=
      ⟨a.length + 1, fun i => if i ≤ a.length then a.state i else middle, by
        intro i h
        rw [ite_eq_left (by omega)]
        by_cases le : i < a.length
        · rw [ite_eq_left (Nat.succ_le_of_lt le)]
          exact a.valid _ le
        · rw [ite_eq_right (by omega), show i = a.length by omega]
          exact first⟩
    have more : a.Extends b := ⟨Nat.le_succ _, fun _ le => ite_eq_left le⟩
    obtain ⟨c, rest, size, endEq⟩ := ih b (ite_eq_right (Nat.not_succ_le_self _))
    exact ⟨c, more.trans rest, by rw [size]; exact Nat.succ_add .., endEq⟩

/-- An increasing family of prefixes has a single limit when their lengths
are unbounded. The result agrees on the entire prefix, including its end. -/
private theorem limit (xs : Nat → PrefixPath step)
    (chain : ∀ i j, i ≤ j → (xs i).Extends (xs j))
    (unbounded : ∀ n, ∃ i, n < (xs i).length) :
    ∃ path : InfiniteTrajectory step, ∀ i, path.state (xs i).length = (xs i).state (xs i).length := by
  let cover := fun n => Classical.choose (unbounded n)
  have large (n) : n < (xs (cover n)).length := Classical.choose_spec (unbounded n)
  let state := fun n => (xs (cover n)).state n
  have agree (i n) (le : n ≤ (xs i).length) : state n = (xs i).state n := by
    rcases Nat.le_total i (cover n) with h|h
    · exact (chain _ _ h).2 _ le
    · exact ((chain _ _ h).2 _ (Nat.le_of_lt (large n))).symm
  refine ⟨⟨state, ?_⟩, fun i => agree i _ (Nat.le_refl _)⟩
  intro n
  rw [agree (cover n) (n+1) (large n)]
  exact (xs (cover n)).valid n (large n)

end PrefixPath

private theorem cofinal (k r : Nat → Nat) (mono : ∀ i, k i ≤ k (i+1))
    (strict : ∀ i, k (i+1) = k i → r (i+1) < r i) :
    ∀ n, ∃ i, n < k i := by
  have progress : ∀ b i, r i ≤ b → ∃ j, k i < k j := by
    intro b
    induction b with
    | zero =>
      intro i le
      have leNext := mono i
      have decrease := strict i
      exact ⟨i+1, by omega⟩
    | succ b ih =>
      intro i le
      rcases Nat.eq_or_lt_of_le (mono i) with eq | lt
      · have := strict i eq.symm
        rw [eq]
        exact ih (i+1) (by omega)
      · exact ⟨_, lt⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨j, h⟩ := progress _ 0 (Nat.le_refl _)
    exact ⟨j, Nat.lt_of_le_of_lt (Nat.zero_le _) h⟩
  | succ n ih =>
    obtain ⟨i, le⟩ := ih
    obtain ⟨j, lt⟩ := progress _ i (Nat.le_refl _)
    exact ⟨j, Nat.lt_of_le_of_lt le lt⟩

/-- Realize the full sequence of matches on a single path. The schedule
can repeat an index only while the rank falls. There is no upper bound on
the new rank after a positive number of target steps. An event records
facts about the chosen segment, such as entry to a generated function. -/
theorem RankedObservedWeakSimulation.matchInfiniteWith
    {source : ObservableTransitionSystem.{uState, uObservation}}
    {target : ObservableTransitionSystem.{vState, vObservation}}
    (sim : RankedObservedWeakSimulation source target)
    (src : InfiniteTrajectory source.step) {start : target.State}
    (init : sim.relation (src.state 0) start)
    (event : Nat → target.State → Nat → target.State → Prop)
    (choose : ∀ i t, sim.relation (src.state i) t →
      ∃ n u, FinitePath target.step n t u ∧ sim.relation (src.state (i+1)) u ∧
        (n = 0 → sim.rank (src.state (i+1)) < sim.rank (src.state i)) ∧ event i t n u) :
    ∃ dst : InfiniteTrajectory target.step, dst.state 0 = start ∧
      ∃ k : Nat → Nat, k 0 = 0 ∧ (∀ i j, i ≤ j → k i ≤ k j) ∧ (∀ n, ∃ i, n < k i) ∧
        (∀ i, k (i+1) = k i → sim.rank (src.state (i+1)) < sim.rank (src.state i)) ∧
        ∀ i, sim.relation (src.state i) (dst.state (k i)) ∧
          sim.observationRel (source.observe (src.state i)) (target.observe (dst.state (k i))) ∧
          event i (dst.state (k i)) (k (i+1) - k i) (dst.state (k (i+1))) := by
  let Point := fun i => {a : PrefixPath target.step //
    sim.relation (src.state i) (a.state a.length)}
  let r := fun i => sim.rank (src.state i)
  have next (i) (a : Point i) : ∃ b : Point (i+1),
      a.val.Extends b.val ∧ (b.val.length = a.val.length → r (i+1) < r i) ∧
      event i (a.val.state a.val.length) (b.val.length - a.val.length) (b.val.state b.val.length) := by
    obtain ⟨n, t, path, related, less, extra⟩ := choose i _ a.property
    obtain ⟨b, longer, length, last⟩ := PrefixPath.append path a.val rfl
    refine ⟨⟨b, by rw [last]; exact related⟩, longer, ?_, ?_⟩
    · exact fun eq => less (Nat.add_left_cancel (length.symm.trans eq))
    · dsimp only
      rw [last, length, Nat.add_sub_cancel_left]
      exact extra
  let first : Point 0 := ⟨⟨0, fun _ => start, by simp⟩, init⟩
  let sequence : ∀ i, Point i := Nat.rec first (fun i a => Classical.choose (next i a))
  let xs := fun i => (sequence i).val
  let k := fun i => (xs i).length
  have adjacent (i) : (xs i).Extends (xs (i+1)) ∧ (k (i+1) = k i → r (i+1) < r i) ∧
      event i ((xs i).state (k i)) (k (i+1) - k i) ((xs (i+1)).state (k (i+1))) :=
    Classical.choose_spec (next i (sequence i))
  have chain (i j) (le : i ≤ j) : (xs i).Extends (xs j) := by
    induction le with
    | refl => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    | step _ ih => exact ih.trans (adjacent _).1
  have large := cofinal k r (fun i => (adjacent i).1.1) (fun i => (adjacent i).2.1)
  obtain ⟨dst, agree⟩ := PrefixPath.limit xs chain large
  refine ⟨dst, agree 0, k, rfl, fun i j h => (chain i j h).1, large, fun i => (adjacent i).2.1, ?_⟩
  intro i
  have hit : sim.relation (src.state i) (dst.state (k i)) := by
    rw [show dst.state (k i) = _ from agree i]
    exact (sequence i).property
  refine ⟨hit, sim.observes hit, ?_⟩
  rw [show dst.state (k i) = _ from agree i, show dst.state (k (i+1)) = _ from agree (i+1)]
  exact (adjacent i).2.2

/-- The ordinary ranked simulation needs no extra evidence on each segment. -/
theorem RankedObservedWeakSimulation.matchInfinite
    {source : ObservableTransitionSystem.{uState, uObservation}}
    {target : ObservableTransitionSystem.{vState, vObservation}}
    (sim : RankedObservedWeakSimulation source target)
    (src : InfiniteTrajectory source.step) {start : target.State}
    (init : sim.relation (src.state 0) start) :
    ∃ dst : InfiniteTrajectory target.step, dst.state 0 = start ∧
      ∃ k : Nat → Nat, k 0 = 0 ∧ (∀ i j, i ≤ j → k i ≤ k j) ∧ (∀ n, ∃ i, n < k i) ∧
        (∀ i, k (i+1) = k i → sim.rank (src.state (i+1)) < sim.rank (src.state i)) ∧
        ∀ i, sim.relation (src.state i) (dst.state (k i)) ∧
          sim.observationRel (source.observe (src.state i)) (target.observe (dst.state (k i))) := by
  obtain ⟨dst, first, k, zero, mono, large, strict, visits⟩ :=
    sim.matchInfiniteWith src init (fun _ _ _ _ => True) (by
      intro i t h
      obtain ⟨n, u, path, next, less⟩ := sim.advance h (src.step_next i)
      exact ⟨n, u, path, next, less, trivial⟩)
  exact ⟨dst, first, k, zero, mono, large, strict, fun i => ⟨(visits i).1, (visits i).2.1⟩⟩

end FirTalos.Correctness
