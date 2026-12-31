module

public import Fir.Compiler.Simulation.Paths

/-!
# Simulation through erased instructions

Lowering of persistent increments and decrements emits no instructions.
Allow the same target state and time in that case, but require a strict
decrease in a natural number associated to the source. Thus every infinite
execution still covers every target time, including on a silent suffix.
-/

@[expose] public section

namespace Fir.Compiler.Simulation

open Fir.LeanIR

/-- An interval of successful steps on the global target clock. A zero
duration interval has identical endpoints and consumes source rank. -/
structure RankedAdvance {target : TraceMachine}
    (relation : Spec.State .bits32 → target.State → Prop)
    (rank : Spec.State .bits32 → Nat) (st next : Spec.State .bits32)
    (time : Nat) (before : target.State) where
  last : Nat
  mono : time ≤ last
  drops : time = last → rank next < rank st
  states : Nat → target.State
  starts : states time = before
  follows : ∀ k, time ≤ k → k < last → target.step k (states k) (states (k + 1))
  related : relation next (states last)

variable {target : TraceMachine} {relation : Spec.State .bits32 → target.State → Prop}
  {rank : Spec.State .bits32 → Nat} {st next : Spec.State .bits32}
  {time : Nat} {before : target.State}

def RankedAdvance.erased (decrease : rank next < rank st) (same : relation next before) :
    RankedAdvance (target := target) relation rank st next time before :=
  ⟨time, Nat.le_refl _, fun _ => decrease, fun _ => before, rfl,
    fun _ lo hi => False.elim (Nat.not_lt_of_le lo hi), same⟩

def RankedAdvance.ofSegment
    (progress : SegmentAdvance (target := target) relation next time before) :
    RankedAdvance (target := target) relation rank st next time before := by
  have pos : time < progress.segment.last :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq progress.beginsAt.symm) progress.segment.nonempty
  exact ⟨progress.segment.last, Nat.le_of_lt pos, fun eq => False.elim ((Nat.ne_of_lt pos) eq),
    progress.segment.states, progress.startsAt, fun k lo hi =>
      progress.segment.follows k (progress.beginsAt.symm ▸ lo) hi, progress.relatedAtEnd⟩

/-- The rank can increase arbitrarily on every nonempty interval. -/
theorem cofinal_of_rank {clock measure : Nat → Nat}
    (mono : ∀ n, clock n ≤ clock (n + 1))
    (drops : ∀ n, clock n = clock (n + 1) → measure (n + 1) < measure n) :
    ∀ k, ∃ n, k ≤ clock n := by
  intro k
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, lo⟩ := ih
    apply Classical.byContradiction
    intro no
    have hi (m : Nat) : clock m ≤ k :=
      Nat.le_of_not_gt fun gt => no ⟨m, gt⟩
    have flat (i : Nat) : clock (n + i) = k := by
      induction i with
      | zero => exact Nat.le_antisymm (hi n) lo
      | succ i ih => exact Nat.le_antisymm (hi _) (ih ▸ mono (n + i))
    have bound (i : Nat) : measure (n + i) + i ≤ measure n := by
      induction i with
      | zero => exact Nat.le_refl _
      | succ i ih =>
        have less := drops (n + i) ((flat i).trans (flat (i + 1)).symm)
        change measure (n + i + 1) + (i + 1) ≤ measure n
        omega
    have impossible := bound (measure n + 1)
    omega

/-- Glue operational intervals without assuming determinism. Repeated clock
values agree because the end and start states of each interval coincide
with the adjacent source checkpoints. -/
theorem path_of_intervals
    (point : Nat → target.State) (clock : Nat → Nat)
    (zero : clock 0 = 0)
    (mono : ∀ n, clock n ≤ clock (n + 1))
    (cofinal : ∀ k, ∃ n, k ≤ clock n)
    (piece : Nat → Nat → target.State)
    (begins : ∀ n, piece n (clock n) = point n)
    (ends : ∀ n, piece n (clock (n + 1)) = point (n + 1))
    (steps : ∀ n k, clock n ≤ k → k < clock (n + 1) →
      target.step k (piece n k) (piece n (k + 1))) :
    ∃ path : TracePath target (point 0), ∀ n, path.states (clock n) = point n := by
  have leClock {i j : Nat} (h : i ≤ j) : clock i ≤ clock j := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (mono _)
  have constant {i j : Nat} (h : i ≤ j) (eq : clock i = clock j) : point i = point j := by
    induction h with
    | refl => rfl
    | @step j h ih =>
      have same := Nat.le_antisymm (leClock h) (Nat.le_trans (mono j) (Nat.le_of_eq eq.symm))
      calc
        point i = point j := ih same
        _ = piece j (clock j) := (begins j).symm
        _ = piece j (clock (j + 1)) := congrArg (piece j) (same.symm.trans eq)
        _ = point (j + 1) := ends j
  have locate (k : Nat) : ∃ n, clock n ≤ k ∧ k < clock (n + 1) := by
    obtain ⟨j, hi⟩ := cofinal (k + 1)
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases lo : clock j ≤ k
      · exact ⟨j, lo, hi⟩
      · exact ih (Nat.lt_of_not_ge lo)
  let ix := fun k => Classical.choose (locate k)
  have atIx (k) : clock (ix k) ≤ k ∧ k < clock (ix k + 1) :=
    Classical.choose_spec (locate k)
  let path := fun k => piece (ix k) k
  have atCut (n) : path (clock n) = point n := by
    let j := ix (clock n)
    have low : clock j ≤ clock n := (atIx _).1
    have high : clock n < clock (j + 1) := (atIx _).2
    have le : n ≤ j := Nat.le_of_not_gt fun lt => Nat.not_le_of_lt high (leClock lt)
    have eq := Nat.le_antisymm (leClock le) low
    exact (congrArg (piece j) eq).trans ((begins j).trans (constant le eq).symm)
  have atPiece (k n) (lo : clock n ≤ k) (hi : k < clock (n + 1)) :
      path k = piece n k := by
    obtain ⟨l, r⟩ := atIx k
    have eq : ix k = n := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt fun lt => Nat.not_le_of_lt hi (Nat.le_trans (leClock lt) l)
      · exact Nat.le_of_not_gt fun lt => Nat.not_le_of_lt r (Nat.le_trans (leClock lt) lo)
    exact congrArg (fun j => piece j k) eq
  refine ⟨⟨path, by simpa only [zero] using atCut 0, ?_⟩, atCut⟩
  intro k
  obtain ⟨n, lo, hi⟩ := locate k
  have same : path (k + 1) = piece n (k + 1) := by
    by_cases more : k + 1 < clock (n + 1)
    · exact atPiece _ n (by omega) more
    · rw [show k + 1 = clock (n + 1) by omega, atCut, ends]
  rw [atPiece k n lo hi, same]
  exact steps n k lo hi

/-- Infinite operational path with a checkpoint for each source state.
For a fixed source run, only the advance obligation on that run is needed. -/
theorem RankedAdvance.liftPath {source : Nat → Spec.State .bits32}
    (initial : relation (source 0) before)
    (advance : ∀ n time current, relation (source n) current →
      Nonempty (RankedAdvance (target := target) relation rank
        (source n) (source (n + 1)) time current)) :
    ∃ (path : TracePath target before) (clock : Nat → Nat), clock 0 = 0 ∧
      (∀ {i j}, i ≤ j → clock i ≤ clock j) ∧ (∀ k, ∃ n, k ≤ clock n) ∧
      ∀ n, relation (source n) (path.states (clock n)) := by
  let Point (n : Nat) := {p : Nat × target.State // relation (source n) p.2}
  let step (n) (p : Point n) := Classical.choice (advance n p.val.1 p.val.2 p.property)
  let atCut : (n : Nat) → Point n := Nat.rec ⟨(0, before), initial⟩
    (fun n p => let block := step n p
                ⟨(block.last, block.states block.last), block.related⟩)
  let clock (n) := (atCut n).val.1
  let point (n) := (atCut n).val.2
  let block (n) := step n (atCut n)
  have mono (n) : clock n ≤ clock (n + 1) := (block n).mono
  have cofinal := cofinal_of_rank (measure := fun n => rank (source n))
    mono (fun n => (block n).drops)
  obtain ⟨path, atPoint⟩ := path_of_intervals (target := target) point clock rfl mono cofinal
    (fun n => (block n).states) (fun n => (block n).starts) (fun n => rfl)
    (fun n => (block n).follows)
  refine ⟨path, clock, rfl, ?_, cofinal, ?_⟩
  · intro i j le
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (mono _)
  · intro n
    rw [atPoint]
    exact (atCut n).property

/-- Public trace refinement with both positive segments and erased steps.
The preservation proof supplies the actual ownership and use facts for the
chosen source execution. The conclusion includes the original raw execution
and the public projection, including panic reports. -/
theorem tier1_ranked_public_refinement
    {TargetResult TargetExhaust : Type}
    {m : Spec.Module} {entry : Lean.Name} {oracle : Spec.ExternalOracle .bits32}
    {policy : Spec.ExclusivityPolicy .bits32}
    {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
    {rt : Spec.Runtime .bits32}
    (evidence : Tier1Evidence m entry oracle policy args base rt)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    (initial : relation (Spec.start m entry args rt) before)
    (event : target.Event → Fir.Compiler.Contract.Observed → Prop)
    (observes : ∀ {s t}, relation s t →
      TraceRel event (target.trace t) (publicObservedTrace m s.rt.trace) ∧
      target.world t = s.rt.world)
    (advance : ∀ (n : Nat) s time current next,
      Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr s →
      relation s current → Spec.step m policy oracle s = .inr next →
      Spec.Owned m s (evidence.cuts n).vars (evidence.cuts n).slots base →
      Spec.StepUse m s next (evidence.cuts n).slots (evidence.cuts (n + 1)).slots
        (Spec.locals (evidence.cuts n).vars base) (Spec.locals (evidence.cuts (n + 1)).vars base) →
      Nonempty (RankedAdvance (target := target) relation rank s next time current)) :
    ∃ (path : TracePath target before) (clock : Nat → Nat), clock 0 = 0 ∧
      (∀ {i j}, i ≤ j → clock i ≤ clock j) ∧ (∀ k, ∃ n, k ≤ clock n) ∧
      (∀ n, relation (states n) (path.states (clock n))) ∧
      (∀ n, TraceRel (RelComp event (PublicObservedEventRel m))
        (target.trace (path.states (clock n))) (Spec.publicTrace m (states n).rt.trace)) ∧
      Spec.Runs m policy oracle (Spec.start m entry args rt)
        ((specTracePath sourcePath).behavior
          (Result := Spec.ObservableValue .bits32) (Exhaust := Empty)) ∧
      Behavior.Refines event (fun _ _ => True) (fun _ _ _ => False)
        (path.behavior (Result := TargetResult) (Exhaust := TargetExhaust))
        ((specPublicTracePath Spec.step_private_world sourcePath).behavior
          (Result := TargetResult) (Exhaust := TargetExhaust)) := by
  have start : relation (states 0) before := sourcePath.start.symm ▸ initial
  have lift (n time current) (h : relation (states n) current) :
      Nonempty (RankedAdvance (target := target) relation rank
        (states n) (states (n + 1)) time current) := by
    have atN := sourcePath.atTime_eq n
    exact advance n _ time current _ atN h (sourcePath.follows n)
      (evidence.preserved.owned n _ atN)
      (evidence.preserved.stepUse n _ atN _ (sourcePath.follows n))
  obtain ⟨path, clock, zero, mono, cofinal, related⟩ :=
    RankedAdvance.liftPath (source := states) start lift
  refine ⟨path, clock, zero, mono, cofinal, related, ?_, specPath_runs_exact sourcePath, ?_⟩
  · intro n
    exact TraceRel.trans (observes (related n)).1 (publicObservedTrace_rel m _)
  · exact cofinalTracePath_behavior_refines path
      (specPublicTracePath Spec.step_private_world sourcePath) clock mono cofinal event
      (fun n => observes (related n))

/-- Consecutive source steps share their exact target checkpoint. The joined
interval can have length zero only if both source steps decreased rank. -/
def RankedAdvance.append {last : Spec.State .bits32}
    (a : RankedAdvance (target := target) relation rank st next time before)
    (b : RankedAdvance (target := target) relation rank next last a.last (a.states a.last)) :
    RankedAdvance (target := target) relation rank st last time before := by
  let path := fun k => if k < a.last then a.states k else b.states k
  have left (k) (le : k ≤ a.last) : path k = a.states k := by
    by_cases lt : k < a.last
    · exact ite_eq_left lt
    · rw [Nat.le_antisymm le (Nat.le_of_not_gt lt)]
      exact (ite_eq_right (Nat.lt_irrefl _)).trans b.starts
  have right (k) (le : a.last ≤ k) : path k = b.states k :=
    ite_eq_right (Nat.not_lt_of_le le)
  refine ⟨b.last, Nat.le_trans a.mono b.mono, ?_, path, (left _ a.mono).trans a.starts, ?_, ?_⟩
  · intro eq
    have same : time = a.last := Nat.le_antisymm a.mono (Nat.le_trans b.mono (Nat.le_of_eq eq.symm))
    exact Nat.lt_trans (b.drops (same.symm.trans eq)) (a.drops same)
  · intro k lo hi
    by_cases lt : k < a.last
    · rw [left k (Nat.le_of_lt lt), left (k + 1) lt]
      exact a.follows k lo lt
    · have le := Nat.le_of_not_gt lt
      rw [right k le, right (k + 1) (Nat.le_succ_of_le le)]
      exact b.follows k le hi
  · rw [right _ b.mono]
    exact b.related

end Fir.Compiler.Simulation
