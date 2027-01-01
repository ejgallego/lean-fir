module

public import Fir.Compiler.Target
public import Fir.Compiler.Contract
public import Fir.LeanIR.Spec.Proofs.Execution
public import Fir.LeanIR.Spec.Ownership.Check

/-! Generic trace facts for lifting state simulations to infinite behaviors.

Finite simulations preserve every observation prefix. Infinite simulations
also need a result when a path never reaches a terminal state. This module
derives that result from the trace carried by each configuration, rather than
assuming a whole behavior correspondence.
-/

@[expose] public section

namespace Fir.Compiler.Simulation

open Fir.Compiler
open Fir.LeanIR
open Fir.LeanIR.Spec

/-- Contract-visible source observations. The source first filters private
events, then applies the same panic/report projection used by `SourceBehaves`.
-/
def publicObservedTrace (m : Spec.Module) (trace : Array (Spec.Event .bits32)) :
    Array Fir.Compiler.Contract.Observed :=
  (Spec.publicTrace m trace).map (Fir.Compiler.Contract.observed m)

/-- Relate a contract observation to the raw event from which it was built. -/
def PublicObservedEventRel (m : Spec.Module)
    (observed : Fir.Compiler.Contract.Observed) (event : Spec.Event .bits32) : Prop :=
  observed = Fir.Compiler.Contract.observed m event

/-- The exact event relation used by the v2 contract, including report events.
The raw side is explicitly the public projection of the full Spec trace. -/
theorem publicObservedTrace_rel (m : Spec.Module)
    (trace : Array (Spec.Event .bits32)) :
    TraceRel (PublicObservedEventRel m) (publicObservedTrace m trace)
      (Spec.publicTrace m trace) := by
  refine ⟨by simp [publicObservedTrace], ?_⟩
  intro i hiObserved hiRaw
  simp only [publicObservedTrace, Array.getElem_map]
  rfl

/-- A machine whose successful transitions extend an append-only observable
trace. Equal trace lengths imply that the visible world has not changed. -/
structure TraceMachine where
  State : Type
  Event : Type
  step : Nat → State → State → Prop
  trace : State → Array Event
  world : State → Nat
  stepExtends : ∀ {n before after}, step n before after →
    TracePrefixRel Eq (trace before) (trace after)
  stableWorld : ∀ {n before after}, step n before after →
    (trace before).size = (trace after).size → world before = world after

/-- Turn a real sum-valued operational stepper into the path interface. A
finite `.inl behavior` is deliberately not a path edge; only successful
`.inr next` transitions extend infinite paths. This matches the generic
structured Wasm target stepper. -/
def TraceMachine.ofStepper {State Event Result : Type}
    (stepper : Nat → State → Sum (Behavior Event Result ExhaustionWitness) State)
    (trace : State → Array Event) (world : State → Nat)
    (stepExtends : ∀ {n before after}, stepper n before = .inr after →
      TracePrefixRel Eq (trace before) (trace after))
    (stableWorld : ∀ {n before after}, stepper n before = .inr after →
      (trace before).size = (trace after).size → world before = world after) :
    TraceMachine where
  State := State
  Event := Event
  step := fun n before after => stepper n before = .inr after
  trace := trace
  world := world
  stepExtends := stepExtends
  stableWorld := stableWorld

@[simp] theorem TraceMachine.ofStepper_step {State Event Result : Type}
    (stepper : Nat → State → Sum (Behavior Event Result ExhaustionWitness) State)
    (trace : State → Array Event) (world : State → Nat)
    (stepExtends : ∀ {n before after}, stepper n before = .inr after →
      TracePrefixRel Eq (trace before) (trace after))
    (stableWorld : ∀ {n before after}, stepper n before = .inr after →
      (trace before).size = (trace after).size → world before = world after)
    (n : Nat) (before after : State) :
    (TraceMachine.ofStepper stepper trace world stepExtends stableWorld).step n before after ↔
      stepper n before = .inr after := Iff.rfl

/-- An infinite sequence of successful transitions. -/
structure TracePath (machine : TraceMachine) (start : machine.State) where
  states : Nat → machine.State
  starts : states 0 = start
  follows : ∀ n, machine.step n (states n) (states (n + 1))

namespace TracePath

variable {machine : TraceMachine} {start : machine.State}

/-- Every later observation extends an earlier trace; if trace lengths agree,
the world agrees too. -/
theorem traceExtends (path : TracePath machine start) {n k : Nat} (le : n ≤ k) :
    TracePrefixRel Eq (machine.trace (path.states n))
      (machine.trace (path.states k)) ∧
      ((machine.trace (path.states n)).size =
          (machine.trace (path.states k)).size →
        machine.world (path.states n) = machine.world (path.states k)) := by
  induction le with
  | refl => exact ⟨⟨Nat.le_refl _, fun _ _ _ => rfl⟩, fun _ => rfl⟩
  | @step k le ih =>
      have last := machine.stepExtends (path.follows k)
      refine ⟨⟨Nat.le_trans ih.1.1 last.1, ?_⟩, ?_⟩
      · intro i hiStart hiFinal
        have hiMiddle : i < (machine.trace (path.states k)).size :=
          Nat.lt_of_lt_of_le hiStart ih.1.1
        exact (ih.1.2 i hiStart hiMiddle).trans (last.2 i hiMiddle hiFinal)
      intro sameSize
      have middleSize :
          (machine.trace (path.states n)).size =
            (machine.trace (path.states k)).size := by
        apply Nat.le_antisymm ih.1.1
        exact Nat.le_trans last.1 (Nat.le_of_eq sameSize.symm)
      have nextSize :
          (machine.trace (path.states k)).size =
            (machine.trace (path.states (k + 1))).size := by
        apply Nat.le_antisymm last.1
        exact Nat.le_of_eq (sameSize.symm.trans middleSize)
      exact (ih.2 middleSize).trans (machine.stableWorld (path.follows k) nextSize)

private theorem grows
    (path : TracePath machine start)
    (notStable : ¬ ∃ n, ∀ k, n ≤ k →
      (machine.trace (path.states n)).size =
        (machine.trace (path.states k)).size) :
    ∀ i, ∃ n, i < (machine.trace (path.states n)).size := by
  have more (n : Nat) : ∃ k,
      (machine.trace (path.states n)).size <
        (machine.trace (path.states k)).size := by
    apply Classical.byContradiction
    intro noMore
    apply notStable
    refine ⟨n, fun k le => Nat.le_antisymm
      (path.traceExtends le).1.1 ?_⟩
    apply Nat.le_of_not_gt
    intro larger
    exact noMore ⟨k, larger⟩
  intro i
  induction i with
  | zero =>
      obtain ⟨k, larger⟩ := more 0
      exact ⟨k, Nat.lt_of_le_of_lt (Nat.zero_le _) larger⟩
  | succ i ih =>
      obtain ⟨n, larger⟩ := ih
      obtain ⟨k, later⟩ := more n
      have succLe : i + 1 ≤ (machine.trace (path.states n)).size := by omega
      have succLt : i + 1 < (machine.trace (path.states k)).size :=
        Nat.lt_of_le_of_lt succLe later
      exact ⟨k, succLt⟩

/-- The behavior induced by an infinite trace path: either the visible trace
eventually stops growing, or it defines an infinite reactive stream. -/
@[no_expose] noncomputable def behavior {Result Exhaust : Type}
    (path : TracePath machine start) : Behavior machine.Event Result Exhaust := by
  classical
  by_cases stable : ∃ n, ∀ k, n ≤ k →
      (machine.trace (path.states n)).size =
        (machine.trace (path.states k)).size
  · exact .silentDiverges
      (machine.trace (path.states stable.choose))
      (machine.world (path.states stable.choose))
  · let stream := fun i =>
      let witness := (grows path stable i).choose
      (machine.trace (path.states witness))[i]'((grows path stable i).choose_spec)
    exact .reacts stream

/-- On a stable path, the chosen behavior is silent divergence with the
eventual trace and world. -/
theorem behavior_silent {Result Exhaust : Type} (path : TracePath machine start)
    (stable : ∃ n, ∀ k, n ≤ k →
      (machine.trace (path.states n)).size =
        (machine.trace (path.states k)).size) :
    path.behavior (Result := Result) (Exhaust := Exhaust) = .silentDiverges
      (machine.trace (path.states stable.choose))
      (machine.world (path.states stable.choose)) := by
  classical
  simp [behavior, stable]

/-- On a path with unbounded trace, the chosen behavior is reactive and its
stream agrees with every trace prefix. -/
theorem behavior_reactive {Result Exhaust : Type} (path : TracePath machine start)
    (notStable : ¬ ∃ n, ∀ k, n ≤ k →
      (machine.trace (path.states n)).size =
        (machine.trace (path.states k)).size) :
    ∃ stream, path.behavior (Result := Result) (Exhaust := Exhaust) = .reacts stream ∧
      (∀ n i, i < (machine.trace (path.states n)).size →
        (machine.trace (path.states n))[i]? = some (stream i)) ∧
      (∀ i, ∃ n, i < (machine.trace (path.states n)).size) := by
  classical
  let witnesses := grows path notStable
  let stream := fun i =>
    let n := (witnesses i).choose
    (machine.trace (path.states n))[i]'((witnesses i).choose_spec)
  refine ⟨stream, ?_, ?_, witnesses⟩
  · simp [behavior, notStable, stream]
  · intro n i hi
    let chosen := (witnesses i).choose
    have chosenValid := (witnesses i).choose_spec
    have stepEq :
        (machine.trace (path.states n))[i]? =
          (machine.trace (path.states chosen))[i]? := by
      rcases Nat.le_total n chosen with before | after
      ·
        have hiChosen : i < (machine.trace (path.states chosen)).size :=
          Nat.lt_of_lt_of_le hi (path.traceExtends before).1.1
        have same := (path.traceExtends before).1.2 i hi hiChosen
        rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hiChosen]
        exact congrArg some same
      ·
        have hiN : i < (machine.trace (path.states n)).size :=
          Nat.lt_of_lt_of_le chosenValid (path.traceExtends after).1.1
        have same := (path.traceExtends after).1.2 i chosenValid hiN
        rw [Array.getElem?_eq_getElem hiN, Array.getElem?_eq_getElem chosenValid]
        exact congrArg some same.symm
    calc
      (machine.trace (path.states n))[i]? =
          (machine.trace (path.states chosen))[i]? := stepEq
      _ = some (stream i) := by
        rw [Array.getElem?_eq_getElem chosenValid]

end TracePath

/-- A nonempty finite segment of a target execution. `first` and `last` are
indices in the target machine's global clock, so `follows` records the actual
indexed target transitions rather than an unindexed reachability claim. -/
structure FiniteTraceSegment (machine : TraceMachine) where
  first : Nat
  last : Nat
  nonempty : first < last
  states : Nat → machine.State
  follows : ∀ k, first ≤ k → k < last →
    machine.step k (states k) (states (k + 1))

namespace FiniteTraceSegment

variable {machine : TraceMachine}

/-- Every intermediate segment trace is a prefix of every later trace in the
same segment. Equal lengths also force equal worlds, including across several
target steps that implement one source transition. -/
theorem traceExtends (segment : FiniteTraceSegment machine) {i j : Nat}
    (hi : segment.first ≤ i) (hij : i ≤ j) (hj : j ≤ segment.last) :
    TracePrefixRel Eq (machine.trace (segment.states i))
      (machine.trace (segment.states j)) ∧
      ((machine.trace (segment.states i)).size =
          (machine.trace (segment.states j)).size →
        machine.world (segment.states i) = machine.world (segment.states j)) := by
  revert hj
  induction hij with
  | refl =>
      intro hj
      exact ⟨⟨Nat.le_refl _, fun _ _ _ => rfl⟩, fun _ => rfl⟩
  | @step j hij ih =>
      intro hjLast
      have hj : j ≤ segment.last := Nat.le_trans (Nat.le_succ j) hjLast
      have ih := ih hj
      have hiJ : segment.first ≤ j := Nat.le_trans hi hij
      have hjLast : j + 1 ≤ segment.last := by omega
      have edge := machine.stepExtends (segment.follows j hiJ (by omega))
      refine ⟨⟨Nat.le_trans ih.1.1 edge.1, ?_⟩, ?_⟩
      · intro k hkStart hkEnd
        have hkMid : k < (machine.trace (segment.states j)).size :=
          Nat.lt_of_lt_of_le hkStart ih.1.1
        exact (ih.1.2 k hkStart hkMid).trans (edge.2 k hkMid hkEnd)
      · intro sameSize
        have midSize :
            (machine.trace (segment.states i)).size =
              (machine.trace (segment.states j)).size := by
          apply Nat.le_antisymm ih.1.1
          exact Nat.le_trans edge.1 (Nat.le_of_eq sameSize.symm)
        have nextSize :
            (machine.trace (segment.states j)).size =
              (machine.trace (segment.states (j + 1))).size := by
          apply Nat.le_antisymm edge.1
          exact Nat.le_of_eq (sameSize.symm.trans midSize)
        exact (ih.2 midSize).trans
          (machine.stableWorld (segment.follows j hiJ (by omega)) nextSize)

end FiniteTraceSegment

/-- A sequence of adjacent nonempty finite target segments whose endpoints
are strictly increasing. The endpoint relation is where each source step is
matched; the segment states retain every intermediate target prefix. -/
structure FiniteTraceSegmentChain (machine : TraceMachine)
    (start : machine.State) where
  endpoints : Nat → Nat
  endpoint_zero : endpoints 0 = 0
  endpoint_strict : ∀ n, endpoints n < endpoints (n + 1)
  segments : Nat → FiniteTraceSegment machine
  segment_first : ∀ n, (segments n).first = endpoints n
  segment_last : ∀ n, (segments n).last = endpoints (n + 1)
  joins : ∀ n,
    (segments n).states (endpoints (n + 1)) =
      (segments (n + 1)).states (endpoints (n + 1))
  starts : (segments 0).states 0 = start

namespace FiniteTraceSegmentChain

variable {machine : TraceMachine} {start : machine.State}

theorem endpoint_mono (chain : FiniteTraceSegmentChain machine start)
    {n k : Nat} (le : n ≤ k) : chain.endpoints n ≤ chain.endpoints k := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step k le ih =>
      exact Nat.le_trans ih (Nat.le_of_lt (chain.endpoint_strict k))

private theorem interval_exists (chain : FiniteTraceSegmentChain machine start)
    (k : Nat) : ∃ n, chain.endpoints n ≤ k ∧ k < chain.endpoints (n + 1) := by
  induction k with
  | zero =>
      refine ⟨0, ?_, ?_⟩
      · simp [chain.endpoint_zero]
      · simpa [chain.endpoint_zero] using chain.endpoint_strict 0
  | succ k ih =>
      obtain ⟨n, lower, upper⟩ := ih
      by_cases inside : k + 1 < chain.endpoints (n + 1)
      · exact ⟨n, Nat.le_trans lower (Nat.le_succ _), inside⟩
      · have boundary : k + 1 = chain.endpoints (n + 1) := by omega
        refine ⟨n + 1, ?_, ?_⟩
        · rw [boundary]
          exact Nat.le_refl _
        · rw [boundary]
          exact chain.endpoint_strict (n + 1)

private noncomputable def interval (chain : FiniteTraceSegmentChain machine start)
    (k : Nat) : Nat := Classical.choose (chain.interval_exists k)

private theorem interval_spec (chain : FiniteTraceSegmentChain machine start)
    (k : Nat) : chain.endpoints (chain.interval k) ≤ k ∧
      k < chain.endpoints (chain.interval k + 1) :=
  Classical.choose_spec (chain.interval_exists k)

/-- Strict endpoint growth makes the segment endpoints cofinal in the target
clock, so every finite target prefix lies below some source-step endpoint. -/
theorem endpoint_cofinal (chain : FiniteTraceSegmentChain machine start)
    (k : Nat) : ∃ n, k ≤ chain.endpoints n := by
  obtain ⟨i, _, hi⟩ := chain.interval_exists k
  exact ⟨i + 1, Nat.le_of_lt hi⟩

private theorem interval_unique (chain : FiniteTraceSegmentChain machine start)
    (k n : Nat) (h : chain.endpoints n ≤ k ∧ k < chain.endpoints (n + 1)) :
    chain.interval k = n := by
  have chosen := chain.interval_spec k
  apply Classical.byContradiction
  intro neq
  have neq' : chain.interval k ≠ n := by
    intro eq
    exact neq eq
  rcases Nat.lt_or_gt_of_ne neq' with less | greater
  · have upper := chain.endpoint_mono (Nat.succ_le_of_lt less)
    exact (Nat.not_lt_of_ge (Nat.le_trans upper h.1)) chosen.2
  · have lower := chain.endpoint_mono (Nat.succ_le_of_lt greater)
    exact (Nat.not_lt_of_ge (Nat.le_trans lower chosen.1)) h.2

private theorem interval_succ (chain : FiniteTraceSegmentChain machine start)
    (k : Nat) (n : Nat) (hn : chain.interval k = n) :
    chain.interval (k + 1) = n ∨ chain.interval (k + 1) = n + 1 := by
  have current := chain.interval_spec k
  rw [hn] at current
  by_cases inside : k + 1 < chain.endpoints (n + 1)
  · left
    apply chain.interval_unique
    exact ⟨Nat.le_trans current.1 (Nat.le_succ _), inside⟩
  · right
    have atBoundary : k + 1 = chain.endpoints (n + 1) := by omega
    have nextStart : chain.endpoints (n + 1) ≤ k + 1 := by omega
    have nextEnd : k + 1 < chain.endpoints (n + 2) := by
      rw [atBoundary]
      exact chain.endpoint_strict (n + 1)
    have hInterval : chain.endpoints (n + 1) ≤ k + 1 ∧
        k + 1 < chain.endpoints ((n + 1) + 1) := by
      simpa [Nat.add_assoc] using And.intro nextStart nextEnd
    simpa [Nat.add_assoc] using chain.interval_unique (k + 1) (n + 1) hInterval

private theorem interval_endpoint (chain : FiniteTraceSegmentChain machine start)
    (n : Nat) : chain.interval (chain.endpoints n) = n :=
  chain.interval_unique (chain.endpoints n) n
    ⟨Nat.le_refl _, chain.endpoint_strict n⟩

/-- Flatten adjacent segments into one infinite path. Strictly increasing
endpoints cover every natural target-step index; a boundary uses the explicit
join equality between the two neighboring finite segments. -/
@[no_expose] noncomputable def toPath (chain : FiniteTraceSegmentChain machine start) :
    TracePath machine start := by
  classical
  let states := fun k => (chain.segments (chain.interval k)).states k
  refine ⟨states, ?_, ?_⟩
  · have firstInterval : chain.interval 0 = 0 := by
      apply chain.interval_unique
      constructor
      · simp [chain.endpoint_zero]
      · exact Nat.zero_lt_of_lt (chain.endpoint_strict 0)
    simpa [states, firstInterval] using chain.starts
  · intro k
    let n := chain.interval k
    have current := chain.interval_spec k
    have firstEq := chain.segment_first n
    have lastEq := chain.segment_last n
    have current' : chain.endpoints n ≤ k ∧ k < chain.endpoints (n + 1) := by
      simpa [n] using current
    have withinStart : (chain.segments n).first ≤ k := by
      rw [firstEq]
      exact current'.1
    have withinLast : k < (chain.segments n).last := by
      rw [lastEq]
      exact current'.2
    have edge := (chain.segments n).follows k withinStart withinLast
    rcases chain.interval_succ k n rfl with same | boundary
    · simpa [states, n, same] using edge
    · have atEnd : k + 1 = chain.endpoints (n + 1) := by
        have next := chain.interval_spec (k + 1)
        have nextStart : chain.endpoints (n + 1) ≤ k + 1 := by
          simpa [boundary] using next.1
        omega
      change machine.step k ((chain.segments n).states k)
        ((chain.segments (chain.interval (k + 1))).states (k + 1))
      rw [boundary, atEnd, ← chain.joins n, ← atEnd]
      exact edge

theorem toPath_at_endpoint (chain : FiniteTraceSegmentChain machine start)
    (n : Nat) :
    (chain.toPath).states (chain.endpoints n) =
      (chain.segments n).states (chain.endpoints n) := by
  simp [toPath, interval_endpoint]

end FiniteTraceSegmentChain

/-- A monotone cofinal clock can repeat target indices when the compiler
erases a source instruction. Observation at those indices still determines
both settled and reactive behavior. -/
theorem cofinalTracePath_behavior_refines
    {TargetResult SourceResult TargetExhaust SourceExhaust : Type}
    {target source : TraceMachine} {targetStart : target.State}
    {sourceStart : source.State}
    (targetPath : TracePath target targetStart)
    (sourcePath : TracePath source sourceStart)
    (clock : Nat → Nat)
    (mono : ∀ {i j}, i ≤ j → clock i ≤ clock j)
    (cofinal : ∀ k, ∃ n, k ≤ clock n)
    (eventRel : target.Event → source.Event → Prop)
    (observes : ∀ n,
      TraceRel eventRel (target.trace (targetPath.states (clock n)))
        (source.trace (sourcePath.states n)) ∧
      target.world (targetPath.states (clock n)) = source.world (sourcePath.states n)) :
    Behavior.Refines eventRel (fun _ _ => True) (fun _ _ _ => False)
      (targetPath.behavior (Result := TargetResult) (Exhaust := TargetExhaust))
      (sourcePath.behavior (Result := SourceResult) (Exhaust := SourceExhaust)) := by
  classical
  let stableTarget : Prop := ∃ n, ∀ k, n ≤ k →
    (target.trace (targetPath.states n)).size =
      (target.trace (targetPath.states k)).size
  let stableSource : Prop := ∃ n, ∀ k, n ≤ k →
    (source.trace (sourcePath.states n)).size =
      (source.trace (sourcePath.states k)).size
  have sourceStable_of_target (h : stableTarget) : stableSource := by
    obtain ⟨t, hStable⟩ := h
    obtain ⟨n, ht⟩ := cofinal t
    refine ⟨n, fun k hk => ?_⟩
    have endpointsLe := mono hk
    calc
      (source.trace (sourcePath.states n)).size =
          (target.trace (targetPath.states (clock n))).size :=
        (observes n).1.1.symm
      _ = (target.trace (targetPath.states (clock k))).size :=
        (hStable (clock n) ht).symm.trans
          (hStable (clock k) (Nat.le_trans ht endpointsLe))
      _ = (source.trace (sourcePath.states k)).size := (observes k).1.1
  have targetStable_of_source (h : stableSource) : stableTarget := by
    obtain ⟨n, hStable⟩ := h
    refine ⟨clock n, fun k hk => ?_⟩
    obtain ⟨j₀, hkEnd₀⟩ := cofinal k
    let j := max n j₀
    have nj : n ≤ j := Nat.le_max_left _ _
    have hkEnd : k ≤ clock j := Nat.le_trans hkEnd₀ (mono (Nat.le_max_right _ _))
    have baseEnd :
        (target.trace (targetPath.states (clock n))).size =
          (target.trace (targetPath.states (clock j))).size := by
      calc
        (target.trace (targetPath.states (clock n))).size =
            (source.trace (sourcePath.states n)).size := (observes n).1.1
        _ = (source.trace (sourcePath.states j)).size := hStable j nj
        _ = (target.trace (targetPath.states (clock j))).size :=
          (observes j).1.1.symm
    have leftLe := (targetPath.traceExtends hk).1.1
    have rightLe := (targetPath.traceExtends hkEnd).1.1
    exact Nat.le_antisymm leftLe
      (Nat.le_trans rightLe (Nat.le_of_eq baseEnd.symm))
  by_cases stableT : stableTarget
  · have stableS := sourceStable_of_target stableT
    rw [targetPath.behavior_silent stableT, sourcePath.behavior_silent stableS]
    let t := stableT.choose
    let hT := stableT.choose_spec
    let s := stableS.choose
    let hS := stableS.choose_spec
    obtain ⟨n0, ht⟩ := cofinal t
    let n := max n0 s
    have n0Le : n0 ≤ n := Nat.le_max_left _ _
    have sLe : s ≤ n := Nat.le_max_right _ _
    have tLe : t ≤ clock n :=
      Nat.le_trans ht (mono n0Le)
    have targetSize := hT (clock n) tLe
    have sourceSize := hS n sLe
    have tExt := targetPath.traceExtends tLe
    have sExt := sourcePath.traceExtends sLe
    have tEq := tExt.1.eq_of_size_eq targetSize
    have sEq := sExt.1.eq_of_size_eq sourceSize
    have atEndpoint := observes n
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · calc
          (target.trace (targetPath.states t)).size =
              (target.trace (targetPath.states (clock n))).size := tEq.1
          _ = (source.trace (sourcePath.states n)).size := atEndpoint.1.1
          _ = (source.trace (sourcePath.states s)).size := sEq.1.symm
      · intro i hiT hiS
        have hiTE : i < (target.trace (targetPath.states (clock n))).size :=
          tEq.1 ▸ hiT
        have hiSE : i < (source.trace (sourcePath.states n)).size := sEq.1 ▸ hiS
        have leftEq := tEq.2 i hiT hiTE
        have rightEq := sEq.2 i hiS hiSE
        have rel := atEndpoint.1.2 i hiTE hiSE
        change eventRel (target.trace (targetPath.states t))[i]
          (source.trace (sourcePath.states s))[i]
        rw [leftEq, rightEq]
        exact rel
    · calc
        target.world (targetPath.states t) =
            target.world (targetPath.states (clock n)) := tExt.2 targetSize
        _ = source.world (sourcePath.states n) := atEndpoint.2
        _ = source.world (sourcePath.states s) := (sExt.2 sourceSize).symm
  · have stableS : ¬ stableSource := by
      intro h
      exact stableT (targetStable_of_source h)
    obtain ⟨tStream, tBehavior, tPrefix, tUnbounded⟩ :=
      targetPath.behavior_reactive stableT
    obtain ⟨sStream, sBehavior, sPrefix, sUnbounded⟩ :=
      sourcePath.behavior_reactive stableS
    rw [tBehavior, sBehavior]
    intro i
    obtain ⟨n, hiSource⟩ := sUnbounded i
    have atN := observes n
    have hiTarget : i <
        (target.trace (targetPath.states (clock n))).size :=
      atN.1.1 ▸ hiSource
    have tValue := tPrefix (clock n) i hiTarget
    have sValue := sPrefix n i hiSource
    have tElem :
        (target.trace (targetPath.states (clock n)))[i] = tStream i := by
      rw [Array.getElem?_eq_getElem hiTarget] at tValue
      exact Option.some.inj tValue
    have sElem : (source.trace (sourcePath.states n))[i] = sStream i := by
      rw [Array.getElem?_eq_getElem hiSource] at sValue
      exact Option.some.inj sValue
    have rel := atN.1.2 i hiTarget hiSource
    rw [tElem, sElem] at rel
    exact rel

/-- Pointwise observations at each state make the induced infinite behaviors
refine each other. The theorem covers both a settled silent suffix and an
unbounded reactive stream. -/
theorem tracePaths_behavior_refines
    {TargetResult SourceResult TargetExhaust SourceExhaust : Type}
    {target source : TraceMachine} {targetStart : target.State}
    {sourceStart : source.State}
    (targetPath : TracePath target targetStart)
    (sourcePath : TracePath source sourceStart)
    (eventRel : target.Event → source.Event → Prop)
    (observes : ∀ n,
      TraceRel eventRel (target.trace (targetPath.states n))
        (source.trace (sourcePath.states n)) ∧
      target.world (targetPath.states n) = source.world (sourcePath.states n)) :
    Behavior.Refines eventRel (fun _ _ => True) (fun _ _ _ => False)
      (targetPath.behavior (Result := TargetResult) (Exhaust := TargetExhaust))
      (sourcePath.behavior (Result := SourceResult) (Exhaust := SourceExhaust)) := by
  exact cofinalTracePath_behavior_refines targetPath sourcePath id (fun h => h)
    (fun k => ⟨k, Nat.le_refl _⟩) eventRel observes

/-- Endpoint observations suffice when every source step is matched by a
nonempty finite target segment. The flattened path covers every actual target
step, intermediate traces remain prefixes by `FiniteTraceSegment.traceExtends`,
and the strictly increasing endpoints are cofinal for reactive behavior. -/
theorem segmentedTracePath_behavior_refines
    {TargetResult SourceResult TargetExhaust SourceExhaust : Type}
    {target source : TraceMachine} {targetStart : target.State}
    {sourceStart : source.State}
    (chain : FiniteTraceSegmentChain target targetStart)
    (sourcePath : TracePath source sourceStart)
    (eventRel : target.Event → source.Event → Prop)
    (observesEndpoint : ∀ n,
      TraceRel eventRel
        (target.trace ((chain.segments n).states (chain.endpoints n)))
        (source.trace (sourcePath.states n)) ∧
      target.world ((chain.segments n).states (chain.endpoints n)) =
        source.world (sourcePath.states n)) :
    Behavior.Refines eventRel (fun _ _ => True) (fun _ _ _ => False)
      ((chain.toPath).behavior (Result := TargetResult) (Exhaust := TargetExhaust))
      (sourcePath.behavior (Result := SourceResult) (Exhaust := SourceExhaust)) := by
  apply cofinalTracePath_behavior_refines chain.toPath sourcePath chain.endpoints
    chain.endpoint_mono chain.endpoint_cofinal eventRel
  intro n
  rw [chain.toPath_at_endpoint]
  exact observesEndpoint n

/-- A valid target exhaustion cut at an arbitrary state of an infinite source
path refines that path's eventual silent or reactive outcome. The cut only
needs to relate to the source trace already reached at that state. -/
theorem exhausted_refines_of_prefix
    {target source : TraceMachine} {sourceStart : source.State}
    {TargetResult TargetExhaust SourceResult SourceExhaust : Type}
    (sourcePath : TracePath source sourceStart)
    (eventRel : target.Event → source.Event → Prop)
    (resultRel : TargetResult → SourceResult → Prop)
    (validCut : Array target.Event → Nat → TargetExhaust → Prop)
    (n : Nat) (cutTrace : Array target.Event) (cutWorld : Nat)
    (cutEvidence : TargetExhaust)
    (cutValid : validCut cutTrace cutWorld cutEvidence)
    (cutPrefix : TracePrefixRel eventRel cutTrace
      (source.trace (sourcePath.states n)))
    (worldAtCut : cutWorld = source.world (sourcePath.states n)) :
    Behavior.Refines eventRel resultRel validCut
      (.exhausted cutTrace cutWorld cutEvidence)
      (sourcePath.behavior (Result := SourceResult) (Exhaust := SourceExhaust)) := by
  classical
  let stable : Prop := ∃ k, ∀ j, k ≤ j →
    (source.trace (sourcePath.states k)).size =
      (source.trace (sourcePath.states j)).size
  by_cases settled : stable
  · rw [sourcePath.behavior_silent (Result := SourceResult)
      (Exhaust := SourceExhaust) settled]
    let cutoff := settled.choose
    have sourcePrefix : TracePrefixRel Eq
        (source.trace (sourcePath.states n))
        (source.trace (sourcePath.states cutoff)) := by
      rcases Nat.le_total n cutoff with before | after
      · exact (sourcePath.traceExtends before).1
      · have sameSize := settled.choose_spec n after
        have exact := (sourcePath.traceExtends after).1.eq_of_size_eq sameSize
        refine ⟨Nat.le_of_eq sameSize.symm, ?_⟩
        intro i hiN hiCutoff
        exact (exact.2 i hiCutoff hiN).symm
    have joinedSize : cutTrace.size ≤
        (source.trace (sourcePath.states cutoff)).size :=
      Nat.le_trans cutPrefix.1 sourcePrefix.1
    refine ⟨cutValid, ?_, ?_⟩
    · refine ⟨joinedSize, ?_⟩
      intro i hiCut hiFinal
      have hiCurrent : i < (source.trace (sourcePath.states n)).size :=
        Nat.lt_of_lt_of_le hiCut cutPrefix.1
      have cutEvent := cutPrefix.2 i hiCut hiCurrent
      have sourceEq := sourcePrefix.2 i hiCurrent hiFinal
      rw [sourceEq] at cutEvent
      exact cutEvent
    · intro sameSize
      have currentSize :
          (source.trace (sourcePath.states n)).size =
            (source.trace (sourcePath.states cutoff)).size := by
        apply Nat.le_antisymm sourcePrefix.1
        exact Nat.le_trans (Nat.le_of_eq sameSize.symm) cutPrefix.1
      have worldSame : source.world (sourcePath.states n) =
          source.world (sourcePath.states cutoff) := by
        rcases Nat.le_total n cutoff with before | after
        · exact (sourcePath.traceExtends before).2 currentSize
        · exact ((sourcePath.traceExtends after).2
            (settled.choose_spec n after)).symm
      exact worldAtCut.trans worldSame
  · obtain ⟨stream, behaviorEq, streamPrefix, _⟩ :=
      sourcePath.behavior_reactive (Result := SourceResult)
        (Exhaust := SourceExhaust) settled
    rw [behaviorEq]
    refine ⟨cutValid, ?_⟩
    intro i hiCut
    have hiCurrent : i < (source.trace (sourcePath.states n)).size :=
      Nat.lt_of_lt_of_le hiCut cutPrefix.1
    have cutEvent := cutPrefix.2 i hiCut hiCurrent
    have sourceEvent := streamPrefix n i hiCurrent
    rw [Array.getElem?_eq_getElem hiCurrent] at sourceEvent
    have sourceEq := Option.some.inj sourceEvent
    rw [sourceEq] at cutEvent
    exact cutEvent

/-! ## Tier 1 typed state evidence -/

open Fir.LeanIR.Spec

/-- The exact cut sequence and typed preservation facts obtained for one
entry that the wide ownership check accepts. The binding facts allow partial
applications and applications. -/
structure Tier1Evidence
    (m : Spec.Module) (entry : Lean.Name) (oracle : Spec.ExternalOracle .bits32)
    (policy : Spec.ExclusivityPolicy .bits32)
    (args : Array (Spec.Value .bits32)) (base : List Spec.Location)
    (rt : Spec.Runtime .bits32) where
  invariant : Spec.State .bits32 → Spec.Cut .bits32 → Prop
  rules : Spec.RC.Rules true m invariant base
  cuts : Nat → Spec.Cut .bits32
  preserved : Spec.Preserved m policy oracle
    (Spec.start m entry args rt) base cuts (clo := true)
  invariantAt : ∀ n s,
    Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr s →
      invariant s (cuts n)

/-- The actual ownership checker supplies the indexed cut and local typed
step-use evidence consumed by `Tier1TraceSimulation`. -/
theorem tier1Evidence_of_check
    {m : Spec.Module} {entry : Lean.Name} {oracle : Spec.ExternalOracle .bits32}
    {policy : Spec.ExclusivityPolicy .bits32}
    {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
    {rt : Spec.Runtime .bits32}
    (checked : Spec.checkTier1Wide .bits32 m entry = .ok ())
    (entryArgs : Spec.EntryArgs m entry args base)
    (initial : Spec.Owned m (Spec.start m entry args rt) [] Spec.noSlots base)
    (admissible : Spec.ExternalOracle.Admissible m oracle) :
    Nonempty (Tier1Evidence m entry oracle policy args base rt) := by
  obtain ⟨invariant, rules, cuts, preserved, invariantAt⟩ :=
    Spec.wide_preservation checked entryArgs initial admissible policy
  exact ⟨⟨invariant, rules, cuts, preserved, invariantAt⟩⟩

/-! The actual Spec machine. -/

/-- The source's real operational relation, packaged with its append-only
trace facts. -/
def specTraceMachine (m : Spec.Module) (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32) : TraceMachine where
  State := Spec.State .bits32
  Event := Spec.Event .bits32
  step := fun _ before after => Spec.step m policy oracle before = .inr after
  trace := fun state => state.rt.trace
  world := fun state => state.rt.world
  stepExtends := by
    intro n before after step
    rcases Spec.step_records step with unchanged | emitted
    · rcases unchanged with ⟨traceEq, worldEq⟩
      refine ⟨by simp [traceEq], ?_⟩
      intro i hiBefore hiAfter
      have same : before.rt.trace[i]? = after.rt.trace[i]? := by simp [traceEq]
      rw [Array.getElem?_eq_getElem hiBefore,
        Array.getElem?_eq_getElem hiAfter] at same
      exact Option.some.inj same
    · rcases emitted with ⟨event, traceEq, _⟩
      refine ⟨by rw [traceEq]; simp, ?_⟩
      intro i hiBefore hiAfter
      have same : before.rt.trace[i]? = after.rt.trace[i]? := by
        rw [traceEq, Array.getElem?_push]
        simp [hiBefore]
        omega
      rw [Array.getElem?_eq_getElem hiBefore,
        Array.getElem?_eq_getElem hiAfter] at same
      exact Option.some.inj same
  stableWorld := by
    intro n before after step sameSize
    rcases Spec.step_records step with unchanged | emitted
    · exact unchanged.2.symm
    · rcases emitted with ⟨event, traceEq, _⟩
      rw [traceEq, Array.size_push] at sameSize
      omega

/-- Publicly projected Spec transitions remain append-only. Equal public
trace lengths preserve world either because the step did not emit an event,
or because an emitted event was private and therefore kept the world fixed. -/
def specPublicTraceMachine (m : Spec.Module) (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (privateStepWorld : ∀ {before after event},
      Spec.step m policy oracle before = .inr after →
      after.rt.trace = before.rt.trace.push event →
      Spec.isPublic m event = false → before.rt.world = after.rt.world) : TraceMachine where
  State := Spec.State .bits32
  Event := Fir.Compiler.Contract.Observed
  step := fun _ before after => Spec.step m policy oracle before = .inr after
  trace := fun state => publicObservedTrace m state.rt.trace
  world := fun state => state.rt.world
  stepExtends := by
    intro n before after step
    rcases Spec.step_records step with unchanged | emitted
    · rcases unchanged with ⟨traceEq, _⟩
      rw [traceEq]
      exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
    · rcases emitted with ⟨event, traceEq, _⟩
      by_cases visible : Spec.isPublic m event = true
      · have projected : publicObservedTrace m after.rt.trace =
            (publicObservedTrace m before.rt.trace).push
              (Fir.Compiler.Contract.observed m event) := by
          simp [publicObservedTrace, Spec.publicTrace, traceEq, Array.map_push, visible]
        refine ⟨by rw [projected]; simp, ?_⟩
        intro i hiBefore hiAfter
        simp only [projected, Array.getElem_push, dite_eq_left hiBefore]
      · have notPublic : Spec.isPublic m event = false := by
          exact Bool.eq_false_iff.mpr visible
        have projected : publicObservedTrace m after.rt.trace =
            publicObservedTrace m before.rt.trace := by
          simp [publicObservedTrace, Spec.publicTrace, traceEq, notPublic]
        rw [projected]
        exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  stableWorld := by
    intro n before after step sameSize
    rcases Spec.step_records step with unchanged | emitted
    · exact unchanged.2.symm
    · rcases emitted with ⟨event, traceEq, _⟩
      by_cases visible : Spec.isPublic m event = true
      · have sizeEq : (publicObservedTrace m after.rt.trace).size =
            (publicObservedTrace m before.rt.trace).size + 1 := by
          simp [publicObservedTrace, Spec.publicTrace, traceEq, Array.map_push, visible]
        omega
      · have notPublic : Spec.isPublic m event = false :=
          Bool.eq_false_iff.mpr visible
        exact privateStepWorld step traceEq notPublic

/-- A real infinite Spec path induces the projected path used by the v2
contract, provided private source events preserve the world. -/
def specPublicTracePath {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {start : Spec.State .bits32}
    {states : Nat → Spec.State .bits32}
    (privateStepWorld : ∀ {before after event},
      Spec.step m policy oracle before = .inr after →
      after.rt.trace = before.rt.trace.push event →
      Spec.isPublic m event = false → before.rt.world = after.rt.world)
    (path : Spec.Path m policy oracle start states) :
    TracePath (specPublicTraceMachine m policy oracle privateStepWorld) start :=
  ⟨states, path.start, path.follows⟩

/-- Public filtering preserves the source world across a private event by the
actual `Spec.external` guard, proved for every successful `Spec.step`. -/
theorem specStepPrivateWorld {m : Spec.Module}
    {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {before after : Spec.State .bits32}
    {event : Spec.Event .bits32}
    (act : Spec.step m policy oracle before = .inr after)
    (pushed : after.rt.trace = before.rt.trace.push event)
    (privateEvent : Spec.isPublic m event = false) :
    before.rt.world = after.rt.world :=
  Spec.step_private_world act pushed privateEvent

private theorem specAtTime_stopped
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {start : Spec.State .bits32}
    {k n : Nat} {behavior : Spec.Outcome .bits32}
    (stopped : Spec.atTime m policy oracle start k = .inl behavior)
    (le : k ≤ n) :
    Spec.atTime m policy oracle start n = .inl behavior := by
  induction le with
  | refl => exact stopped
  | @step n le ih =>
      rw [Spec.atTime, ih]

/-- A concrete infinite Spec path viewed as a generic trace path. -/
def specTracePath {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {start : Spec.State .bits32}
    {states : Nat → Spec.State .bits32}
    (path : Spec.Path m policy oracle start states) :
    TracePath (specTraceMachine m policy oracle) start where
  states := states
  starts := path.start
  follows := path.follows

/-- The generic behavior of the actual Spec path is itself an infinite
operational `Runs` outcome. A stable trace settles with a stable world; an
unbounded trace supplies the exact event stream required by `Emits`. -/
theorem specPath_runs_exact
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {start : Spec.State .bits32}
    {states : Nat → Spec.State .bits32}
    (path : Spec.Path m policy oracle start states) :
    Spec.Runs m policy oracle start
      ((specTracePath path).behavior
        (Result := Spec.ObservableValue .bits32) (Exhaust := Empty)) := by
  classical
  let tracePath := specTracePath path
  by_cases stable : ∃ n, ∀ k, n ≤ k →
      (states n).rt.trace.size = (states k).rt.trace.size
  · rw [tracePath.behavior_silent
      (Result := Spec.ObservableValue .bits32) (Exhaust := Empty) stable]
    let cut := stable.choose
    let trace := (states cut).rt.trace
    let world := (states cut).rt.world
    have settles : Spec.Settles states trace world := by
      refine ⟨cut, ?_⟩
      intro k later
      have ext := Spec.Path.extendsTrace path later
      have sameSize := stable.choose_spec k later
      have exact := ext.2.2 sameSize
      exact ⟨exact.1, exact.2⟩
    exact .silent path settles
  · obtain ⟨events, behaviorEq, traceMatches, unbounded⟩ :=
      tracePath.behavior_reactive
        (Result := Spec.ObservableValue .bits32) (Exhaust := Empty) stable
    rw [behaviorEq]
    exact .reactive path ⟨traceMatches, unbounded⟩

/-- A strong local simulation from one `Spec` transition to one successful
target transition. Every local correspondence receives the ownership cut and
the typed `StepUse` fact established by Tier 1 preservation. -/
structure Tier1TraceSimulation
    {m : Spec.Module} {entry : Lean.Name} {oracle : Spec.ExternalOracle .bits32}
    {policy : Spec.ExclusivityPolicy .bits32}
    {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
    {rt : Spec.Runtime .bits32}
    (evidence : Tier1Evidence m entry oracle policy args base rt)
    (target : TraceMachine) where
  relation : Spec.State .bits32 → target.State → Prop
  eventRel : target.Event → Spec.Event .bits32 → Prop
  observes : ∀ {source targetState}, relation source targetState →
    TraceRel eventRel (target.trace targetState) source.rt.trace ∧
      target.world targetState = source.rt.world
  advance : ∀ (n : Nat) (source : Spec.State .bits32) (targetState : target.State)
      (next : Spec.State .bits32),
    (hAt : Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source) →
    relation source targetState →
    (step : Spec.step m policy oracle source = .inr next) →
    (owned : Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base) →
    (stepUse : Spec.StepUse m source next (evidence.cuts n).slots
      (evidence.cuts (n + 1)).slots
      (Spec.locals (evidence.cuts n).vars base)
      (Spec.locals (evidence.cuts (n + 1)).vars base)) →
      ∃ targetNext, target.step n targetState targetNext ∧ relation next targetNext

/-- Public-only one-step simulation. It intentionally has no raw full-trace
observation premise: private events may be erased by `publicObservedTrace`. -/
structure Tier1PublicTraceSimulation
    {m : Spec.Module} {entry : Lean.Name} {oracle : Spec.ExternalOracle .bits32}
    {policy : Spec.ExclusivityPolicy .bits32}
    {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
    {rt : Spec.Runtime .bits32}
    (evidence : Tier1Evidence m entry oracle policy args base rt)
    (target : TraceMachine) where
  relation : Spec.State .bits32 → target.State → Prop
  publicEventRel : target.Event → Fir.Compiler.Contract.Observed → Prop
  observesPublic : ∀ {source targetState}, relation source targetState →
    TraceRel publicEventRel (target.trace targetState)
      (publicObservedTrace m source.rt.trace) ∧
      target.world targetState = source.rt.world
  advance : ∀ (n : Nat) (source : Spec.State .bits32) (targetState : target.State)
      (next : Spec.State .bits32),
    (hAt : Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source) →
    relation source targetState →
    (step : Spec.step m policy oracle source = .inr next) →
    (owned : Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base) →
    (stepUse : Spec.StepUse m source next (evidence.cuts n).slots
      (evidence.cuts (n + 1)).slots
      (Spec.locals (evidence.cuts n).vars base)
      (Spec.locals (evidence.cuts (n + 1)).vars base)) →
      ∃ targetNext, target.step n targetState targetNext ∧ relation next targetNext

/-- The result of matching one successful source step with a nonempty finite
sequence of actual indexed target steps. -/
structure SegmentAdvance
    {target : TraceMachine}
    (relation : Spec.State .bits32 → target.State → Prop)
    (sourceNext : Spec.State .bits32) (targetIndex : Nat) (targetState : target.State) where
  segment : FiniteTraceSegment target
  beginsAt : segment.first = targetIndex
  startsAt : segment.states targetIndex = targetState
  relatedAtEnd : relation sourceNext (segment.states segment.last)

/-- A Tier 1 local simulation in which one successful source transition may
consume a nonempty finite target segment. Every edge retains its global target
index; `FiniteTraceSegment.traceExtends` supplies intermediate trace-prefix
and world facts. -/
structure Tier1TraceSegmentSimulation
    {m : Spec.Module} {entry : Lean.Name} {oracle : Spec.ExternalOracle .bits32}
    {policy : Spec.ExclusivityPolicy .bits32}
    {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
    {rt : Spec.Runtime .bits32}
    (evidence : Tier1Evidence m entry oracle policy args base rt)
    (target : TraceMachine) where
  relation : Spec.State .bits32 → target.State → Prop
  eventRel : target.Event → Spec.Event .bits32 → Prop
  observes : ∀ {source targetState}, relation source targetState →
    TraceRel eventRel (target.trace targetState) source.rt.trace ∧
      target.world targetState = source.rt.world
  advanceSegment : ∀ (n : Nat) (source : Spec.State .bits32)
      (targetIndex : Nat) (targetState : target.State) (next : Spec.State .bits32),
    (hAt : Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source) →
    relation source targetState →
    (step : Spec.step m policy oracle source = .inr next) →
    (owned : Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base) →
    (stepUse : Spec.StepUse m source next (evidence.cuts n).slots
      (evidence.cuts (n + 1)).slots
      (Spec.locals (evidence.cuts n).vars base)
      (Spec.locals (evidence.cuts (n + 1)).vars base)) →
      SegmentAdvance relation next targetIndex targetState

/-- Public-only finite-segment simulation. Its local relation observes just
the report-aware public projection, so private source events may stutter. -/
structure Tier1PublicTraceSegmentSimulation
    {m : Spec.Module} {entry : Lean.Name} {oracle : Spec.ExternalOracle .bits32}
    {policy : Spec.ExclusivityPolicy .bits32}
    {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
    {rt : Spec.Runtime .bits32}
    (evidence : Tier1Evidence m entry oracle policy args base rt)
    (target : TraceMachine) where
  relation : Spec.State .bits32 → target.State → Prop
  publicEventRel : target.Event → Fir.Compiler.Contract.Observed → Prop
  observesPublic : ∀ {source targetState}, relation source targetState →
    TraceRel publicEventRel (target.trace targetState)
      (publicObservedTrace m source.rt.trace) ∧
      target.world targetState = source.rt.world
  advanceSegment : ∀ (n : Nat) (source : Spec.State .bits32)
      (targetIndex : Nat) (targetState : target.State) (next : Spec.State .bits32),
    (hAt : Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source) →
    relation source targetState →
    (step : Spec.step m policy oracle source = .inr next) →
    (owned : Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base) →
    (stepUse : Spec.StepUse m source next (evidence.cuts n).slots
      (evidence.cuts (n + 1)).slots
      (Spec.locals (evidence.cuts n).vars base)
      (Spec.locals (evidence.cuts (n + 1)).vars base)) →
      SegmentAdvance relation next targetIndex targetState

namespace Tier1TraceSimulation

variable {m : Spec.Module} {entry : Lean.Name}
  {oracle : Spec.ExternalOracle .bits32} {policy : Spec.ExclusivityPolicy .bits32}
  {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
  {rt : Spec.Runtime .bits32}
  {evidence : Tier1Evidence m entry oracle policy args base rt}
  {target : TraceMachine}

/-- One chosen target successor together with its operational and relation
proofs. -/
structure LiftStep
    (simulation : Tier1TraceSimulation evidence target)
    (sourceNext : Spec.State .bits32) (current : target.State) (n : Nat) where
  next : target.State
  advances : target.step n current next
  related : simulation.relation sourceNext next

/-- Lift an infinite concrete Spec path by repeatedly applying the local
typed-step simulation. Tier 1 ownership and StepUse evidence are supplied from
the actual indexed preservation sequence at each time. -/
theorem liftPath
    (simulation : Tier1TraceSimulation evidence target)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ targetPath : TracePath target targetStart,
      ∀ n, simulation.relation (states n) (targetPath.states n) := by
  classical
  let nextAt (n : Nat) (current : target.State)
      (related : simulation.relation (states n) current) :
      LiftStep simulation (states (n + 1)) current n := by
    let hAt := sourcePath.atTime_eq n
    let hStep := sourcePath.follows n
    let hAdvance := simulation.advance n (states n) current
      (states (n + 1)) hAt related hStep
      (evidence.preserved.owned n (states n) hAt)
      (evidence.preserved.stepUse n (states n) hAt (states (n + 1)) hStep)
    let next := Classical.choose hAdvance
    exact ⟨next, (Classical.choose_spec hAdvance).1, (Classical.choose_spec hAdvance).2⟩
  let targetAt : (n : Nat) →
      {current : target.State // simulation.relation (states n) current} :=
    Nat.rec ⟨targetStart, by simpa [sourcePath.start] using initial⟩
      (fun n current =>
        let next := nextAt n current.val current.property
        ⟨next.next, next.related⟩)
  refine ⟨{
    states := fun n => (targetAt n).val
    starts := by rfl
    follows := ?_ }, ?_⟩
  · intro n
    change target.step n (targetAt n).val (targetAt (n + 1)).val
    dsimp only [targetAt]
    exact (nextAt n (targetAt n).val (targetAt n).property).advances
  · intro n
    exact (targetAt n).property

/-- Lift a finite source prefix through the same local step correspondence.
The final source state remains related so a separate terminal/error bridge can
decide its outcome without assuming the whole behavior. -/
theorem liftFinitePrefix
    (simulation : Tier1TraceSimulation evidence target)
    (length : Nat) (states : Nat → Spec.State .bits32)
    (sourceStarts : states 0 = Spec.start m entry args rt)
    (sourceAt : ∀ n, n ≤ length →
      Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr (states n))
    (sourceStep : ∀ n, n < length →
      Spec.step m policy oracle (states n) = .inr (states (n + 1)))
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ targetAt : ∀ n, n ≤ length → target.State,
      targetAt 0 (Nat.zero_le length) = targetStart ∧
      (∀ n hn, simulation.relation (states n) (targetAt n hn)) ∧
      (∀ n hn,
        target.step n (targetAt n (Nat.le_of_succ_le hn)) (targetAt (n + 1) hn)) := by
  classical
  let nextAt (n : Nat)
      (current : {targetState : target.State // simulation.relation (states n) targetState})
      (hNext : n + 1 ≤ length) : LiftStep simulation (states (n + 1)) current.val n := by
    let hPrev : n ≤ length := Nat.le_of_succ_le hNext
    let hAt := sourceAt n hPrev
    let hStep := sourceStep n (Nat.lt_of_succ_le hNext)
    let hAdvance := simulation.advance n (states n) current.val
      (states (n + 1)) hAt current.property hStep
      (evidence.preserved.owned n (states n) hAt)
      (evidence.preserved.stepUse n (states n) hAt (states (n + 1)) hStep)
    let next := Classical.choose hAdvance
    exact ⟨next, (Classical.choose_spec hAdvance).1, (Classical.choose_spec hAdvance).2⟩
  let targetSub : (n : Nat) → n ≤ length →
      {targetState : target.State // simulation.relation (states n) targetState} :=
    Nat.rec
      (fun _ => ⟨targetStart, by simpa [sourceStarts] using initial⟩)
      (fun n previous hNext =>
        let hPrev : n ≤ length := Nat.le_of_succ_le hNext
        let current := previous hPrev
        let next := nextAt n current hNext
        ⟨next.next, next.related⟩)
  let targetAt := fun n hn => (targetSub n hn).val
  refine ⟨targetAt, ?_, ?_, ?_⟩
  · rfl
  · intro n hn
    exact (targetSub n hn).property
  · intro n hn
    change target.step n (targetSub n (Nat.le_of_succ_le hn)).val
      (targetSub (n + 1) hn).val
    dsimp only [targetSub]
    exact (nextAt n (targetSub n (Nat.le_of_succ_le hn)) hn).advances

/-- The local terminal-step side of a finite simulation. `terminalStep` is
instantiated by the target's real `.inl` transition; its result relation is
CompCert refinement, so valid exhaustion and goesWrong-prefix obligations stay
explicit. -/
structure FiniteTerminalSimulation
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1TraceSimulation evidence target) where
  resultRel : TargetResult → Spec.ObservableValue .bits32 → Prop
  validCut : target.State → Array target.Event → Nat → TargetExhaust → Prop
  terminalStep : Nat → target.State → Behavior target.Event TargetResult TargetExhaust → Prop
  advanceTerminal : ∀ (n : Nat) (source : Spec.State .bits32)
      (targetState : target.State) (sourceBehavior : Spec.Outcome .bits32),
    (hAt : Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source) →
    simulation.relation source targetState →
    (hStop : Spec.step m policy oracle source = .inl sourceBehavior) →
    (owned : Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base) →
    (guard : ∀ tr, Spec.step m policy oracle source = .inl (.goesWrong tr) →
      Spec.ShapeGuard m source) →
    ∃ targetBehavior, terminalStep n targetState targetBehavior ∧
      Behavior.Refines simulation.eventRel resultRel (validCut targetState)
        targetBehavior sourceBehavior

/-- Extend a finite successful prefix to its actual terminal source step.
The Tier 1 cut and any goesWrong shape guard are passed to a local terminal
correspondence; its refinement handles exact outcomes, valid exhausted cuts,
and CompCert wrong-prefix behavior. -/
theorem liftFiniteOutcome
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1TraceSimulation evidence target)
    (terminal : FiniteTerminalSimulation
      (TargetResult := TargetResult) (TargetExhaust := TargetExhaust) simulation)
    (length : Nat) (states : Nat → Spec.State .bits32)
    (sourceStarts : states 0 = Spec.start m entry args rt)
    (sourceAt : ∀ n, n ≤ length →
      Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr (states n))
    (sourceStep : ∀ n, n < length →
      Spec.step m policy oracle (states n) = .inr (states (n + 1)))
    (sourceStop : ∃ sourceBehavior,
      Spec.step m policy oracle (states length) = .inl sourceBehavior)
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ targetAt : ∀ n, n ≤ length → target.State,
      targetAt 0 (Nat.zero_le length) = targetStart ∧
      (∀ n hn, simulation.relation (states n) (targetAt n hn)) ∧
      ∃ sourceBehavior targetBehavior,
        Spec.step m policy oracle (states length) = .inl sourceBehavior ∧
        terminal.terminalStep length (targetAt length (Nat.le_refl _)) targetBehavior ∧
        Behavior.Refines simulation.eventRel terminal.resultRel
          (terminal.validCut (targetAt length (Nat.le_refl _)))
          targetBehavior sourceBehavior := by
  obtain ⟨targetAt, starts, related, follows⟩ :=
    simulation.liftFinitePrefix length states sourceStarts sourceAt sourceStep initial
  obtain ⟨sourceBehavior, stopped⟩ := sourceStop
  let hAt := sourceAt length (Nat.le_refl _)
  obtain ⟨targetBehavior, targetTerminal, refines⟩ := terminal.advanceTerminal
    length (states length) (targetAt length (Nat.le_refl _)) sourceBehavior
    hAt (related length (Nat.le_refl _)) stopped
    (evidence.preserved.owned length (states length) hAt)
    (evidence.preserved.guard length (states length) hAt)
  exact ⟨targetAt, starts, related,
    sourceBehavior, targetBehavior, stopped, targetTerminal, refines⟩

/-- The local validity and prefix obligations for a target exhaustion that
occurs while the source continues. `terminalStep` is the actual target
stepper's terminal relation, not a whole-run behavior predicate. -/
structure EarlyCutSimulation
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1TraceSimulation evidence target) where
  resultRel : TargetResult → Spec.ObservableValue .bits32 → Prop
  validCut : target.State → Array target.Event → Nat → TargetExhaust → Prop
  terminalStep : Nat → target.State → Behavior target.Event TargetResult TargetExhaust → Prop
  cutSound : ∀ (n : Nat) (source : Spec.State .bits32) (targetState : target.State)
      (trace : Array target.Event) (world : Nat) (cutEvidence : TargetExhaust),
    (hAt : Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source) →
    simulation.relation source targetState →
    Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base →
    terminalStep n targetState (.exhausted trace world cutEvidence) →
    validCut targetState trace world cutEvidence ∧
    TracePrefixRel simulation.eventRel trace source.rt.trace ∧
    world = target.world targetState

/-- Public counterpart of the early-cut contract: a target exhaustion relates
to the filtered, report-aware source trace at the reached Spec state. -/
structure PublicEarlyCutSimulation
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1PublicTraceSimulation evidence target) where
  resultRel : TargetResult → Spec.ObservableValue .bits32 → Prop
  validCut : target.State → Array target.Event → Nat → TargetExhaust → Prop
  terminalStep : Nat → target.State → Behavior target.Event TargetResult TargetExhaust → Prop
  cutSound : ∀ (n : Nat) (source : Spec.State .bits32) (targetState : target.State)
      (trace : Array target.Event) (world : Nat) (cutEvidence : TargetExhaust),
    (hAt : Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source) →
    simulation.relation source targetState →
    Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base →
    terminalStep n targetState (.exhausted trace world cutEvidence) →
    validCut targetState trace world cutEvidence ∧
    TracePrefixRel simulation.publicEventRel trace (publicObservedTrace m source.rt.trace) ∧
    world = target.world targetState

end Tier1TraceSimulation

namespace Tier1TraceSegmentSimulation

variable {m : Spec.Module} {entry : Lean.Name}
  {oracle : Spec.ExternalOracle .bits32} {policy : Spec.ExclusivityPolicy .bits32}
  {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
  {rt : Spec.Runtime .bits32}
  {evidence : Tier1Evidence m entry oracle policy args base rt}
  {target : TraceMachine}

/-- Lift an infinite Spec path by choosing one nonempty finite target segment
for every successful source transition. Flattening the cofinal endpoint chain
proves coverage at every actual target-step index. -/
theorem liftPath
    (simulation : Tier1TraceSegmentSimulation evidence target)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ chain : FiniteTraceSegmentChain target targetStart,
      ∀ n, simulation.relation (states n)
        ((chain.toPath).states (chain.endpoints n)) := by
  classical
  let initialEndpoint :
      {p : Nat × target.State // simulation.relation (states 0) p.2} :=
    ⟨(0, targetStart), by simpa [sourcePath.start] using initial⟩
  let advanceAt (n : Nat)
      (current : {p : Nat × target.State // simulation.relation (states n) p.2}) :
      SegmentAdvance simulation.relation (states (n + 1)) current.val.1 current.val.2 := by
    let hAt := sourcePath.atTime_eq n
    exact simulation.advanceSegment n (states n) current.val.1 current.val.2
      (states (n + 1)) hAt current.property (sourcePath.follows n)
      (evidence.preserved.owned n (states n) hAt)
      (evidence.preserved.stepUse n (states n) hAt
        (states (n + 1)) (sourcePath.follows n))
  let endpointAt : (n : Nat) →
      {p : Nat × target.State // simulation.relation (states n) p.2} :=
    Nat.rec initialEndpoint (fun n current =>
      let advance := advanceAt n current
      ⟨(advance.segment.last, advance.segment.states advance.segment.last),
        advance.relatedAtEnd⟩)
  let chain : FiniteTraceSegmentChain target targetStart := {
    endpoints := fun n => (endpointAt n).val.1
    endpoint_zero := rfl
    endpoint_strict := by
      intro n
      let advance := advanceAt n (endpointAt n)
      have nextTime : (endpointAt (n + 1)).val.1 = advance.segment.last := rfl
      calc
        (endpointAt n).val.1 = advance.segment.first := advance.beginsAt.symm
        _ < advance.segment.last := advance.segment.nonempty
        _ = (endpointAt (n + 1)).val.1 := nextTime.symm
    segments := fun n => (advanceAt n (endpointAt n)).segment
    segment_first := by
      intro n
      exact (advanceAt n (endpointAt n)).beginsAt
    segment_last := by
      intro n
      rfl
    joins := by
      intro n
      let previous := advanceAt n (endpointAt n)
      let next := advanceAt (n + 1) (endpointAt (n + 1))
      have endpointTime : (endpointAt (n + 1)).val.1 = previous.segment.last := rfl
      have endpointState : (endpointAt (n + 1)).val.2 =
          previous.segment.states previous.segment.last := rfl
      calc
        previous.segment.states ((endpointAt (n + 1)).val.1) =
            previous.segment.states previous.segment.last :=
          congrArg previous.segment.states endpointTime
        _ = (endpointAt (n + 1)).val.2 := endpointState.symm
        _ = next.segment.states ((endpointAt (n + 1)).val.1) := next.startsAt.symm
    starts := by
      change (advanceAt 0 initialEndpoint).segment.states 0 = targetStart
      simpa [initialEndpoint] using (advanceAt 0 initialEndpoint).startsAt
  }
  refine ⟨chain, ?_⟩
  intro n
  have advance := advanceAt n (endpointAt n)
  have atEndpoint :
      (chain.segments n).states (chain.endpoints n) = (endpointAt n).val.2 := by
    change (advanceAt n (endpointAt n)).segment.states ((endpointAt n).val.1) =
      (endpointAt n).val.2
    exact (advanceAt n (endpointAt n)).startsAt
  rw [chain.toPath_at_endpoint, atEndpoint]
  exact (endpointAt n).property

/-- Lift a finite successful source prefix through nonempty target segments.
Each output segment carries all actual indexed target steps and relates its
end state to the next Spec state. -/
theorem liftFinitePrefix
    (simulation : Tier1TraceSegmentSimulation evidence target)
    (length : Nat) (states : Nat → Spec.State .bits32)
    (sourceStarts : states 0 = Spec.start m entry args rt)
    (sourceAt : ∀ n, n ≤ length →
      Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr (states n))
    (sourceStep : ∀ n, n < length →
      Spec.step m policy oracle (states n) = .inr (states (n + 1)))
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ targetTime : ∀ n, n ≤ length → Nat,
    ∃ targetAt : ∀ n, n ≤ length → target.State,
      targetTime 0 (Nat.zero_le length) = 0 ∧
      targetAt 0 (Nat.zero_le length) = targetStart ∧
      (∀ n hn, simulation.relation (states n) (targetAt n hn)) ∧
      (∀ n (hn : n + 1 ≤ length),
        ∃ segment : FiniteTraceSegment target,
          segment.first = targetTime n (Nat.le_of_succ_le hn) ∧
          segment.last = targetTime (n + 1) hn ∧
          segment.states segment.first = targetAt n (Nat.le_of_succ_le hn) ∧
          simulation.relation (states (n + 1)) (segment.states segment.last)) := by
  classical
  let initialEndpoint :
      {p : Nat × target.State // simulation.relation (states 0) p.2} :=
    ⟨(0, targetStart), by simpa [sourceStarts] using initial⟩
  let nextAt (n : Nat)
      (current : {p : Nat × target.State // simulation.relation (states n) p.2})
      (hNext : n + 1 ≤ length) :
      SegmentAdvance simulation.relation (states (n + 1)) current.val.1 current.val.2 := by
    let hPrev : n ≤ length := Nat.le_of_succ_le hNext
    let hAt := sourceAt n hPrev
    let hStep := sourceStep n (Nat.lt_of_succ_le hNext)
    exact simulation.advanceSegment n (states n) current.val.1 current.val.2
      (states (n + 1)) hAt current.property hStep
      (evidence.preserved.owned n (states n) hAt)
      (evidence.preserved.stepUse n (states n) hAt (states (n + 1)) hStep)
  let targetSub : (n : Nat) → n ≤ length →
      {p : Nat × target.State // simulation.relation (states n) p.2} :=
    Nat.rec (fun _ => initialEndpoint) (fun n previous hNext =>
      let current := previous (Nat.le_of_succ_le hNext)
      let advance := nextAt n current hNext
      ⟨(advance.segment.last, advance.segment.states advance.segment.last),
        advance.relatedAtEnd⟩)
  let targetTime := fun n hn => (targetSub n hn).val.1
  let targetAt := fun n hn => (targetSub n hn).val.2
  refine ⟨targetTime, targetAt, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro n hn
    exact (targetSub n hn).property
  · intro n hn
    let current := targetSub n (Nat.le_of_succ_le hn)
    let advance := nextAt n current hn
    refine ⟨advance.segment, ?_, ?_, ?_, ?_⟩
    · change advance.segment.first = current.val.1
      exact advance.beginsAt
    · rfl
    · change advance.segment.states advance.segment.first = current.val.2
      rw [advance.beginsAt]
      exact advance.startsAt
    · exact advance.relatedAtEnd

/-- Terminal correspondence after a segmented successful prefix. The target
terminal callback is indexed by both the source step number and the actual
target clock reached by the preceding segment chain. -/
structure FiniteSegmentTerminalSimulation
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1TraceSegmentSimulation evidence target) where
  resultRel : TargetResult → Spec.ObservableValue .bits32 → Prop
  validCut : target.State → Array target.Event → Nat → TargetExhaust → Prop
  terminalStep : Nat → Nat → target.State →
    Behavior target.Event TargetResult TargetExhaust → Prop
  advanceTerminal : ∀ (n : Nat) (source : Spec.State .bits32)
      (targetIndex : Nat) (targetState : target.State)
      (sourceBehavior : Spec.Outcome .bits32),
    Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source →
    simulation.relation source targetState →
    Spec.step m policy oracle source = .inl sourceBehavior →
    Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base →
    (∀ tr, Spec.step m policy oracle source = .inl (.goesWrong tr) →
      Spec.ShapeGuard m source) →
    ∃ targetBehavior, terminalStep n targetIndex targetState targetBehavior ∧
      Behavior.Refines simulation.eventRel resultRel (validCut targetState)
        targetBehavior sourceBehavior

/-- Lift a finite source run, including its real terminal step, through the
same nonempty target segments used by the infinite path theorem. -/
theorem liftFiniteOutcome
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1TraceSegmentSimulation evidence target)
    (terminal : FiniteSegmentTerminalSimulation
      (TargetResult := TargetResult) (TargetExhaust := TargetExhaust) simulation)
    (length : Nat) (states : Nat → Spec.State .bits32)
    (sourceStarts : states 0 = Spec.start m entry args rt)
    (sourceAt : ∀ n, n ≤ length →
      Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr (states n))
    (sourceStep : ∀ n, n < length →
      Spec.step m policy oracle (states n) = .inr (states (n + 1)))
    (sourceStop : ∃ sourceBehavior,
      Spec.step m policy oracle (states length) = .inl sourceBehavior)
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ targetTime : ∀ n, n ≤ length → Nat,
    ∃ targetAt : ∀ n, n ≤ length → target.State,
      targetTime 0 (Nat.zero_le length) = 0 ∧
      targetAt 0 (Nat.zero_le length) = targetStart ∧
      (∀ n hn, simulation.relation (states n) (targetAt n hn)) ∧
      (∀ n (hn : n + 1 ≤ length),
        ∃ segment : FiniteTraceSegment target,
          segment.first = targetTime n (Nat.le_of_succ_le hn) ∧
          segment.last = targetTime (n + 1) hn ∧
          segment.states segment.first = targetAt n (Nat.le_of_succ_le hn) ∧
          simulation.relation (states (n + 1)) (segment.states segment.last)) ∧
      ∃ sourceBehavior targetBehavior,
        Spec.step m policy oracle (states length) = .inl sourceBehavior ∧
        terminal.terminalStep length (targetTime length (Nat.le_refl _))
          (targetAt length (Nat.le_refl _)) targetBehavior ∧
        Behavior.Refines simulation.eventRel terminal.resultRel
          (terminal.validCut (targetAt length (Nat.le_refl _)))
          targetBehavior sourceBehavior := by
  obtain ⟨targetTime, targetAt, startsTime, startsState, related, segments⟩ :=
    simulation.liftFinitePrefix length states sourceStarts sourceAt sourceStep
      initial
  obtain ⟨sourceBehavior, stopped⟩ := sourceStop
  let hAt := sourceAt length (Nat.le_refl _)
  obtain ⟨targetBehavior, targetTerminal, refines⟩ := terminal.advanceTerminal
    length (states length) (targetTime length (Nat.le_refl _))
    (targetAt length (Nat.le_refl _)) sourceBehavior hAt
    (related length (Nat.le_refl _)) stopped
    (evidence.preserved.owned length (states length) hAt)
    (evidence.preserved.guard length (states length) hAt)
  exact ⟨targetTime, targetAt, startsTime, startsState, related, segments,
    sourceBehavior, targetBehavior, stopped, targetTerminal, refines⟩

end Tier1TraceSegmentSimulation

namespace Tier1PublicTraceSimulation

variable {m : Spec.Module} {entry : Lean.Name}
  {oracle : Spec.ExternalOracle .bits32} {policy : Spec.ExclusivityPolicy .bits32}
  {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
  {rt : Spec.Runtime .bits32}
  {evidence : Tier1Evidence m entry oracle policy args base rt}
  {target : TraceMachine}

/-- The target's report-aware public observations relate back to the exact raw
public Spec events that produced them. This is the event relation used by v2
consumers that inspect raw source events. -/
theorem observesPublicRaw
    (simulation : Tier1PublicTraceSimulation evidence target)
    {source : Spec.State .bits32} {targetState : target.State}
    (related : simulation.relation source targetState) :
    TraceRel (RelComp simulation.publicEventRel (PublicObservedEventRel m))
      (target.trace targetState) (Spec.publicTrace m source.rt.trace) ∧
      target.world targetState = source.rt.world := by
  obtain ⟨observed, world⟩ := simulation.observesPublic related
  exact ⟨TraceRel.trans observed (publicObservedTrace_rel m source.rt.trace), world⟩

/-- Lift a Spec path using public-only local observations. This construction
does not request equality with the unfiltered source trace. -/
theorem liftPath
    (simulation : Tier1PublicTraceSimulation evidence target)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ targetPath : TracePath target targetStart,
      ∀ n, simulation.relation (states n) (targetPath.states n) := by
  classical
  let nextAt (n : Nat) (current : target.State)
      (related : simulation.relation (states n) current) :
      {next : target.State // simulation.relation (states (n + 1)) next} := by
    let hAt := sourcePath.atTime_eq n
    let hStep := sourcePath.follows n
    let hAdvance := simulation.advance n (states n) current (states (n + 1))
      hAt related hStep
      (evidence.preserved.owned n (states n) hAt)
      (evidence.preserved.stepUse n (states n) hAt (states (n + 1)) hStep)
    exact ⟨Classical.choose hAdvance, (Classical.choose_spec hAdvance).2⟩
  let targetAt : (n : Nat) →
      {current : target.State // simulation.relation (states n) current} :=
    Nat.rec ⟨targetStart, by simpa [sourcePath.start] using initial⟩
      (fun n current => nextAt n current.val current.property)
  refine ⟨{
    states := fun n => (targetAt n).val
    starts := by rfl
    follows := ?_ }, ?_⟩
  · intro n
    change target.step n (targetAt n).val (targetAt (n + 1)).val
    dsimp only [targetAt]
    exact (Classical.choose_spec
      (simulation.advance n (states n) (targetAt n).val (states (n + 1))
        (sourcePath.atTime_eq n) (targetAt n).property (sourcePath.follows n)
        (evidence.preserved.owned n (states n) (sourcePath.atTime_eq n))
        (evidence.preserved.stepUse n (states n) (sourcePath.atTime_eq n)
          (states (n + 1)) (sourcePath.follows n)))).1
  · intro n
    exact (targetAt n).property

/-- Public path refinement uses only the report-aware public relation and the
source theorem preserving worlds across private events. -/
theorem liftPath_public_behavior_refines
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1PublicTraceSimulation evidence target)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ targetPath : TracePath target targetStart,
      (∀ n, simulation.relation (states n) (targetPath.states n)) ∧
      (∀ n, TraceRel
        (RelComp simulation.publicEventRel (PublicObservedEventRel m))
        (target.trace (targetPath.states n))
        (Spec.publicTrace m (states n).rt.trace)) ∧
      Spec.Runs m policy oracle (Spec.start m entry args rt)
        ((specTracePath sourcePath).behavior
          (Result := Spec.ObservableValue .bits32) (Exhaust := Empty)) ∧
      Behavior.Refines simulation.publicEventRel (fun _ _ => True) (fun _ _ _ => False)
        (targetPath.behavior (Result := TargetResult) (Exhaust := TargetExhaust))
        ((specPublicTracePath specStepPrivateWorld sourcePath).behavior
          (Result := TargetResult) (Exhaust := TargetExhaust)) := by
  obtain ⟨targetPath, related⟩ := simulation.liftPath sourcePath initial
  refine ⟨targetPath, related, ?_, specPath_runs_exact sourcePath, ?_⟩
  · intro n
    exact (simulation.observesPublicRaw (related n)).1
  exact tracePaths_behavior_refines
    (TargetResult := TargetResult) (SourceResult := TargetResult)
    (TargetExhaust := TargetExhaust) (SourceExhaust := TargetExhaust)
    targetPath (specPublicTracePath specStepPrivateWorld sourcePath)
    simulation.publicEventRel (fun n => simulation.observesPublic (related n))

end Tier1PublicTraceSimulation

namespace Tier1PublicTraceSegmentSimulation

variable {m : Spec.Module} {entry : Lean.Name}
  {oracle : Spec.ExternalOracle .bits32} {policy : Spec.ExclusivityPolicy .bits32}
  {args : Array (Spec.Value .bits32)} {base : List Spec.Location}
  {rt : Spec.Runtime .bits32}
  {evidence : Tier1Evidence m entry oracle policy args base rt}
  {target : TraceMachine}

/-- Relate each report-aware target observation back to its raw public source
event, retaining the exact Spec event projection needed by v2 consumers. -/
theorem observesPublicRaw
    (simulation : Tier1PublicTraceSegmentSimulation evidence target)
    {source : Spec.State .bits32} {targetState : target.State}
    (related : simulation.relation source targetState) :
    TraceRel (RelComp simulation.publicEventRel (PublicObservedEventRel m))
      (target.trace targetState) (Spec.publicTrace m source.rt.trace) ∧
      target.world targetState = source.rt.world := by
  obtain ⟨observed, world⟩ := simulation.observesPublic related
  exact ⟨TraceRel.trans observed (publicObservedTrace_rel m source.rt.trace), world⟩

/-- Lift a Spec path through nonempty finite target segments using public-only
observations. A private source event can therefore occupy a positive silent
segment without requiring a target trace event. -/
theorem liftPath
    (simulation : Tier1PublicTraceSegmentSimulation evidence target)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ chain : FiniteTraceSegmentChain target targetStart,
      ∀ n, simulation.relation (states n)
        ((chain.toPath).states (chain.endpoints n)) := by
  classical
  let initialEndpoint :
      {p : Nat × target.State // simulation.relation (states 0) p.2} :=
    ⟨(0, targetStart), by simpa [sourcePath.start] using initial⟩
  let advanceAt (n : Nat)
      (current : {p : Nat × target.State // simulation.relation (states n) p.2}) :
      SegmentAdvance simulation.relation (states (n + 1)) current.val.1 current.val.2 := by
    let hAt := sourcePath.atTime_eq n
    exact simulation.advanceSegment n (states n) current.val.1 current.val.2
      (states (n + 1)) hAt current.property (sourcePath.follows n)
      (evidence.preserved.owned n (states n) hAt)
      (evidence.preserved.stepUse n (states n) hAt
        (states (n + 1)) (sourcePath.follows n))
  let endpointAt : (n : Nat) →
      {p : Nat × target.State // simulation.relation (states n) p.2} :=
    Nat.rec initialEndpoint (fun n current =>
      let advance := advanceAt n current
      ⟨(advance.segment.last, advance.segment.states advance.segment.last),
        advance.relatedAtEnd⟩)
  let chain : FiniteTraceSegmentChain target targetStart := {
    endpoints := fun n => (endpointAt n).val.1
    endpoint_zero := rfl
    endpoint_strict := by
      intro n
      let advance := advanceAt n (endpointAt n)
      have nextTime : (endpointAt (n + 1)).val.1 = advance.segment.last := rfl
      calc
        (endpointAt n).val.1 = advance.segment.first := advance.beginsAt.symm
        _ < advance.segment.last := advance.segment.nonempty
        _ = (endpointAt (n + 1)).val.1 := nextTime.symm
    segments := fun n => (advanceAt n (endpointAt n)).segment
    segment_first := fun n => (advanceAt n (endpointAt n)).beginsAt
    segment_last := by intro n; rfl
    joins := by
      intro n
      let previous := advanceAt n (endpointAt n)
      let next := advanceAt (n + 1) (endpointAt (n + 1))
      have endpointTime : (endpointAt (n + 1)).val.1 = previous.segment.last := rfl
      have endpointState : (endpointAt (n + 1)).val.2 =
          previous.segment.states previous.segment.last := rfl
      calc
        previous.segment.states ((endpointAt (n + 1)).val.1) =
            previous.segment.states previous.segment.last :=
          congrArg previous.segment.states endpointTime
        _ = (endpointAt (n + 1)).val.2 := endpointState.symm
        _ = next.segment.states ((endpointAt (n + 1)).val.1) := next.startsAt.symm
    starts := by
      change (advanceAt 0 initialEndpoint).segment.states 0 = targetStart
      simpa [initialEndpoint] using (advanceAt 0 initialEndpoint).startsAt
  }
  refine ⟨chain, ?_⟩
  intro n
  have advance := advanceAt n (endpointAt n)
  have atEndpoint :
      (chain.segments n).states (chain.endpoints n) = (endpointAt n).val.2 := by
    change (advanceAt n (endpointAt n)).segment.states ((endpointAt n).val.1) =
      (endpointAt n).val.2
    exact (advanceAt n (endpointAt n)).startsAt
  rw [chain.toPath_at_endpoint, atEndpoint]
  exact (endpointAt n).property

/-- Public segment refinement needs only projected endpoint observations. -/
theorem liftPath_public_behavior_refines
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1PublicTraceSegmentSimulation evidence target)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ chain : FiniteTraceSegmentChain target targetStart,
      (∀ n, simulation.relation (states n)
        ((chain.toPath).states (chain.endpoints n))) ∧
      (∀ n, TraceRel
        (RelComp simulation.publicEventRel (PublicObservedEventRel m))
        (target.trace ((chain.toPath).states (chain.endpoints n)))
        (Spec.publicTrace m (states n).rt.trace)) ∧
      Spec.Runs m policy oracle (Spec.start m entry args rt)
        ((specTracePath sourcePath).behavior
          (Result := Spec.ObservableValue .bits32) (Exhaust := Empty)) ∧
      Behavior.Refines simulation.publicEventRel (fun _ _ => True) (fun _ _ _ => False)
        ((chain.toPath).behavior (Result := TargetResult) (Exhaust := TargetExhaust))
        ((specPublicTracePath specStepPrivateWorld sourcePath).behavior
          (Result := TargetResult) (Exhaust := TargetExhaust)) := by
  obtain ⟨chain, related⟩ := simulation.liftPath sourcePath initial
  refine ⟨chain, related, ?_, specPath_runs_exact sourcePath, ?_⟩
  · intro n
    have endpointRelated : simulation.relation (states n)
        ((chain.toPath).states (chain.endpoints n)) := related n
    exact (simulation.observesPublicRaw endpointRelated).1
  exact segmentedTracePath_behavior_refines
    (TargetResult := TargetResult) (SourceResult := TargetResult)
    (TargetExhaust := TargetExhaust) (SourceExhaust := TargetExhaust)
    chain (specPublicTracePath specStepPrivateWorld sourcePath)
    simulation.publicEventRel (fun n => by
      have endpointRelated : simulation.relation (states n)
          ((chain.segments n).states (chain.endpoints n)) := by
        rw [← chain.toPath_at_endpoint]
        exact related n
      simpa [specPublicTracePath, specPublicTraceMachine] using
        simulation.observesPublic endpointRelated)

end Tier1PublicTraceSegmentSimulation

end Fir.Compiler.Simulation
