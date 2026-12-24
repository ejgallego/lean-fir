import Fir.Compiler.Target
import Fir.LeanIR.Spec.Execution
import Fir.LeanIR.Spec.OwnershipCheck

/-! Generic trace facts for lifting state simulations to infinite behaviors.

Finite simulations preserve every observation prefix. Infinite simulations
also need a result when a path never reaches a terminal state. This module
derives that result from the trace carried by each configuration, rather than
assuming a whole behavior correspondence.
-/

namespace Fir.Compiler.Simulation

open Fir.Compiler
open Fir.LeanIR
open Fir.LeanIR.Spec

/-- A machine whose successful transitions extend an append-only observable
trace. Equal trace lengths imply that the visible world has not changed. -/
structure TraceMachine where
  State : Type
  Event : Type
  step : State → State → Prop
  trace : State → Array Event
  world : State → Nat
  stepExtends : ∀ {before after}, step before after →
    TracePrefixRel Eq (trace before) (trace after)
  stableWorld : ∀ {before after}, step before after →
    (trace before).size = (trace after).size → world before = world after

/-- An infinite sequence of successful transitions. -/
structure TracePath (machine : TraceMachine) (start : machine.State) where
  states : Nat → machine.State
  starts : states 0 = start
  follows : ∀ n, machine.step (states n) (states (n + 1))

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
noncomputable def behavior {Result Exhaust : Type}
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
  classical
  let stableTarget : Prop := ∃ n, ∀ k, n ≤ k →
    (target.trace (targetPath.states n)).size =
      (target.trace (targetPath.states k)).size
  let stableSource : Prop := ∃ n, ∀ k, n ≤ k →
    (source.trace (sourcePath.states n)).size =
      (source.trace (sourcePath.states k)).size
  have sourceStable_of_target (h : stableTarget) : stableSource := by
    obtain ⟨n, hStable⟩ := h
    refine ⟨n, fun k hk => ?_⟩
    calc
      (source.trace (sourcePath.states n)).size =
          (target.trace (targetPath.states n)).size := (observes n).1.1.symm
      _ = (target.trace (targetPath.states k)).size := hStable k hk
      _ = (source.trace (sourcePath.states k)).size := (observes k).1.1
  have targetStable_of_source (h : stableSource) : stableTarget := by
    obtain ⟨n, hStable⟩ := h
    refine ⟨n, fun k hk => ?_⟩
    calc
      (target.trace (targetPath.states n)).size =
          (source.trace (sourcePath.states n)).size := (observes n).1.1
      _ = (source.trace (sourcePath.states k)).size := hStable k hk
      _ = (target.trace (targetPath.states k)).size := (observes k).1.1.symm
  by_cases stableT : stableTarget
  · have stableS := sourceStable_of_target stableT
    rw [targetPath.behavior_silent stableT, sourcePath.behavior_silent stableS]
    let nT := stableT.choose
    let hStableT := stableT.choose_spec
    let nS := stableS.choose
    let hStableS := stableS.choose_spec
    let k := max nT nS
    have nTle : nT ≤ k := Nat.le_max_left _ _
    have nSle : nS ≤ k := Nat.le_max_right _ _
    have tExt := targetPath.traceExtends nTle
    have sExt := sourcePath.traceExtends nSle
    have tSize := hStableT k nTle
    have sSize := hStableS k nSle
    have tEq := tExt.1.eq_of_size_eq tSize
    have sEq := sExt.1.eq_of_size_eq sSize
    have atK := observes k
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · calc
          (target.trace (targetPath.states nT)).size =
              (target.trace (targetPath.states k)).size := tEq.1
          _ = (source.trace (sourcePath.states k)).size := atK.1.1
          _ = (source.trace (sourcePath.states nS)).size := sEq.1.symm
      · intro i hiT hiS
        have hiTK : i < (target.trace (targetPath.states k)).size := tEq.1 ▸ hiT
        have hiSK : i < (source.trace (sourcePath.states k)).size := sEq.1 ▸ hiS
        have leftEq := tEq.2 i hiT hiTK
        have rightEq := sEq.2 i hiS hiSK
        have rel := atK.1.2 i hiTK hiSK
        change eventRel (target.trace (targetPath.states nT))[i]
          (source.trace (sourcePath.states nS))[i]
        rw [leftEq, rightEq]
        exact rel
    · calc
        target.world (targetPath.states nT) = target.world (targetPath.states k) :=
          tExt.2 tSize
        _ = source.world (sourcePath.states k) := atK.2
        _ = source.world (sourcePath.states nS) := (sExt.2 sSize).symm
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
    have hiTarget : i < (target.trace (targetPath.states n)).size :=
      atN.1.1 ▸ hiSource
    have tValue := tPrefix n i hiTarget
    have sValue := sPrefix n i hiSource
    have tElem : (target.trace (targetPath.states n))[i] = tStream i := by
      rw [Array.getElem?_eq_getElem hiTarget] at tValue
      exact Option.some.inj tValue
    have sElem : (source.trace (sourcePath.states n))[i] = sStream i := by
      rw [Array.getElem?_eq_getElem hiSource] at sValue
      exact Option.some.inj sValue
    have rel := atN.1.2 i hiTarget hiSource
    rw [tElem, sElem] at rel
    exact rel

/-- The trace facts a source outcome needs after an already reached prefix.
Reactive outcomes need a stream prefix; finite outcomes need a trace prefix
and preserve the final world if no later visible event occurs. -/
def TraceFuture {Event Result Exhaust : Type}
    (behavior : Behavior Event Result Exhaust) (trace : Array Event) (world : Nat) : Prop :=
  match behavior with
  | .terminates finalTrace finalWorld _
  | .definedFail finalTrace finalWorld _
  | .silentDiverges finalTrace finalWorld
  | .exhausted finalTrace finalWorld _ =>
      TracePrefixRel Eq trace finalTrace ∧
        (trace.size = finalTrace.size → world = finalWorld)
  | .reacts stream => StreamPrefixRel Eq trace stream
  | .goesWrong finalTrace => TracePrefixRel Eq trace finalTrace

/-- An exhausted target prefix refines any source outcome whose remaining
trace/stream facts are known. The goesWrong branch uses CompCert's permitted
wrong-prefix direction. -/
theorem exhausted_refines_of_future
    {TargetEvent SourceEvent TargetResult SourceResult TargetExhaust SourceExhaust : Type}
    (eventRel : TargetEvent → SourceEvent → Prop)
    (resultRel : TargetResult → SourceResult → Prop)
    (validCut : Array TargetEvent → Nat → TargetExhaust → Prop)
    (cutTrace : Array TargetEvent) (cutWorld : Nat) (cutEvidence : TargetExhaust)
    (currentTrace : Array SourceEvent) (currentWorld : Nat)
    (cutValid : validCut cutTrace cutWorld cutEvidence)
    (cutPrefix : TracePrefixRel eventRel cutTrace currentTrace)
    (worldAtCut : cutWorld = currentWorld)
    {sourceBehavior : Behavior SourceEvent SourceResult SourceExhaust}
    (future : TraceFuture sourceBehavior currentTrace currentWorld) :
    Behavior.Refines eventRel resultRel validCut
      (.exhausted cutTrace cutWorld cutEvidence) sourceBehavior := by
  cases sourceBehavior with
  | terminates finalTrace finalWorld result =>
      rcases future with ⟨futurePrefix, futureWorld⟩
      have joined : TracePrefixRel eventRel cutTrace finalTrace := by
        refine ⟨Nat.le_trans cutPrefix.1 futurePrefix.1, ?_⟩
        intro i hiCut hiFinal
        have hiCurrent := Nat.lt_of_lt_of_le hiCut cutPrefix.1
        have event := cutPrefix.2 i hiCut hiCurrent
        have same := futurePrefix.2 i hiCurrent hiFinal
        rw [same] at event
        exact event
      have worldEq : cutTrace.size = finalTrace.size → cutWorld = finalWorld := by
        intro sameSize
        have currentSize : currentTrace.size = finalTrace.size := by
          apply Nat.le_antisymm futurePrefix.1
          exact Nat.le_trans (Nat.le_of_eq sameSize.symm) cutPrefix.1
        exact worldAtCut.trans (futureWorld currentSize)
      exact ⟨cutValid, joined, worldEq⟩
  | definedFail finalTrace finalWorld failure =>
      rcases future with ⟨futurePrefix, futureWorld⟩
      have joined : TracePrefixRel eventRel cutTrace finalTrace := by
        refine ⟨Nat.le_trans cutPrefix.1 futurePrefix.1, ?_⟩
        intro i hiCut hiFinal
        have hiCurrent := Nat.lt_of_lt_of_le hiCut cutPrefix.1
        have event := cutPrefix.2 i hiCut hiCurrent
        have same := futurePrefix.2 i hiCurrent hiFinal
        rw [same] at event
        exact event
      have worldEq : cutTrace.size = finalTrace.size → cutWorld = finalWorld := by
        intro sameSize
        have currentSize : currentTrace.size = finalTrace.size := by
          apply Nat.le_antisymm futurePrefix.1
          exact Nat.le_trans (Nat.le_of_eq sameSize.symm) cutPrefix.1
        exact worldAtCut.trans (futureWorld currentSize)
      exact ⟨cutValid, joined, worldEq⟩
  | silentDiverges finalTrace finalWorld =>
      rcases future with ⟨futurePrefix, futureWorld⟩
      have joined : TracePrefixRel eventRel cutTrace finalTrace := by
        refine ⟨Nat.le_trans cutPrefix.1 futurePrefix.1, ?_⟩
        intro i hiCut hiFinal
        have hiCurrent := Nat.lt_of_lt_of_le hiCut cutPrefix.1
        have event := cutPrefix.2 i hiCut hiCurrent
        have same := futurePrefix.2 i hiCurrent hiFinal
        rw [same] at event
        exact event
      have worldEq : cutTrace.size = finalTrace.size → cutWorld = finalWorld := by
        intro sameSize
        have currentSize : currentTrace.size = finalTrace.size := by
          apply Nat.le_antisymm futurePrefix.1
          exact Nat.le_trans (Nat.le_of_eq sameSize.symm) cutPrefix.1
        exact worldAtCut.trans (futureWorld currentSize)
      exact ⟨cutValid, joined, worldEq⟩
  | reacts stream =>
      refine ⟨cutValid, ?_⟩
      intro i hiCut
      have hiCurrent := Nat.lt_of_lt_of_le hiCut cutPrefix.1
      have event := cutPrefix.2 i hiCut hiCurrent
      have same := future i hiCurrent
      rw [same] at event
      exact event
  | goesWrong finalTrace =>
      have joined : TracePrefixRel eventRel cutTrace finalTrace := by
        refine ⟨Nat.le_trans cutPrefix.1 future.1, ?_⟩
        intro i hiCut hiFinal
        have hiCurrent := Nat.lt_of_lt_of_le hiCut cutPrefix.1
        have event := cutPrefix.2 i hiCut hiCurrent
        have same := future.2 i hiCurrent hiFinal
        rw [same] at event
        exact event
      exact ⟨cutValid, Or.inl joined⟩
  | exhausted finalTrace finalWorld evidence =>
      rcases future with ⟨futurePrefix, futureWorld⟩
      have joined : TracePrefixRel eventRel cutTrace finalTrace := by
        refine ⟨Nat.le_trans cutPrefix.1 futurePrefix.1, ?_⟩
        intro i hiCut hiFinal
        have hiCurrent := Nat.lt_of_lt_of_le hiCut cutPrefix.1
        have event := cutPrefix.2 i hiCut hiCurrent
        have same := futurePrefix.2 i hiCurrent hiFinal
        rw [same] at event
        exact event
      have worldEq : cutTrace.size = finalTrace.size → cutWorld = finalWorld := by
        intro sameSize
        have currentSize : currentTrace.size = finalTrace.size := by
          apply Nat.le_antisymm futurePrefix.1
          exact Nat.le_trans (Nat.le_of_eq sameSize.symm) cutPrefix.1
        exact worldAtCut.trans (futureWorld currentSize)
      exact ⟨cutValid, joined, worldEq⟩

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
accepted Tier 1 entry. -/
structure Tier1Evidence
    (m : Spec.Module) (entry : Lean.Name) (oracle : Spec.ExternalOracle .bits32)
    (policy : Spec.ExclusivityPolicy .bits32)
    (args : Array (Spec.Value .bits32)) (base : List Spec.Location)
    (rt : Spec.Runtime .bits32) where
  invariant : Spec.State .bits32 → Spec.Cut .bits32 → Prop
  rules : Spec.RC.Rules true m invariant base
  cuts : Nat → Spec.Cut .bits32
  preserved : Spec.Preserved m policy oracle
    (Spec.start m entry args rt) base cuts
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
    (checked : Spec.checkTier1Ownership .bits32 m entry = .ok ())
    (entryArgs : Spec.EntryArgs m entry args base)
    (initial : Spec.Owned m (Spec.start m entry args rt) [] Spec.noSlots base)
    (admissible : Spec.ExternalOracle.Admissible m oracle) :
    Nonempty (Tier1Evidence m entry oracle policy args base rt) := by
  obtain ⟨invariant, rules, cuts, preserved, invariantAt⟩ :=
    Spec.tier1_preservation checked entryArgs initial admissible policy
  exact ⟨⟨invariant, rules, cuts, preserved, invariantAt⟩⟩

/-! The actual Spec machine. -/

/-- The source's real operational relation, packaged with its append-only
trace facts. -/
def specTraceMachine (m : Spec.Module) (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32) : TraceMachine where
  State := Spec.State .bits32
  Event := Spec.Event .bits32
  step := fun before after => Spec.step m policy oracle before = .inr after
  trace := fun state => state.rt.trace
  world := fun state => state.rt.world
  stepExtends := by
    intro before after step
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
    intro before after step sameSize
    rcases Spec.step_records step with unchanged | emitted
    · exact unchanged.2.symm
    · rcases emitted with ⟨event, traceEq, _⟩
      rw [traceEq, Array.size_push] at sameSize
      omega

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

/-- In particular, every infinite Spec path has an infinite outcome. -/
theorem specPath_has_infinite_run
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {start : Spec.State .bits32}
    {states : Nat → Spec.State .bits32}
    (path : Spec.Path m policy oracle start states) :
    ∃ raw, Spec.Runs m policy oracle start raw :=
  ⟨_, specPath_runs_exact path⟩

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
      ∃ targetNext, target.step targetState targetNext ∧ relation next targetNext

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
    (sourceNext : Spec.State .bits32) (current : target.State) where
  next : target.State
  advances : target.step current next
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
      LiftStep simulation (states (n + 1)) current := by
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
    change target.step (targetAt n).val (targetAt (n + 1)).val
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
        target.step (targetAt n (Nat.le_of_succ_le hn)) (targetAt (n + 1) hn)) := by
  classical
  let nextAt (n : Nat)
      (current : {targetState : target.State // simulation.relation (states n) targetState})
      (hNext : n + 1 ≤ length) : LiftStep simulation (states (n + 1)) current.val := by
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
    change target.step (targetSub n (Nat.le_of_succ_le hn)).val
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
  terminalStep : target.State → Behavior target.Event TargetResult TargetExhaust → Prop
  advanceTerminal : ∀ (n : Nat) (source : Spec.State .bits32)
      (targetState : target.State) (sourceBehavior : Spec.Outcome .bits32),
    (hAt : Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source) →
    simulation.relation source targetState →
    (hStop : Spec.step m policy oracle source = .inl sourceBehavior) →
    (owned : Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base) →
    (guard : ∀ tr, Spec.step m policy oracle source = .inl (.goesWrong tr) →
      Spec.ShapeGuard m source) →
    ∃ targetBehavior, terminalStep targetState targetBehavior ∧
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
        terminal.terminalStep (targetAt length (Nat.le_refl _)) targetBehavior ∧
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
  terminalStep : target.State → Behavior target.Event TargetResult TargetExhaust → Prop
  cutSound : ∀ (n : Nat) (source : Spec.State .bits32) (targetState : target.State)
      (trace : Array target.Event) (world : Nat) (cutEvidence : TargetExhaust),
    (hAt : Spec.atTime m policy oracle (Spec.start m entry args rt) n = .inr source) →
    simulation.relation source targetState →
    Spec.Owned m source (evidence.cuts n).vars (evidence.cuts n).slots base →
    terminalStep targetState (.exhausted trace world cutEvidence) →
    validCut targetState trace world cutEvidence ∧
    TracePrefixRel simulation.eventRel trace source.rt.trace ∧
    world = target.world targetState

/-- An observed target exhaustion at any finite prefix of an infinite source
path refines the source's actual silent/reactive run. -/
theorem exhaustedRun_refines_infiniteSource
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1TraceSimulation evidence target)
    (cut : EarlyCutSimulation
      (TargetResult := TargetResult) (TargetExhaust := TargetExhaust) simulation)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    (n : Nat) (targetState : target.State)
    (related : simulation.relation (states n) targetState)
    (trace : Array target.Event) (world : Nat) (cutEvidence : TargetExhaust)
    (terminal : cut.terminalStep targetState
      (.exhausted trace world cutEvidence)) :
    Behavior.Refines simulation.eventRel cut.resultRel (cut.validCut targetState)
      (.exhausted trace world cutEvidence)
      ((specTracePath sourcePath).behavior
        (Result := Spec.ObservableValue .bits32) (Exhaust := Empty)) := by
  let hAt := sourcePath.atTime_eq n
  have cutFacts := cut.cutSound n (states n) targetState
    trace world cutEvidence hAt related
    (evidence.preserved.owned n (states n) hAt) terminal
  have worldAt := (simulation.observes related).2
  exact exhausted_refines_of_prefix
    (specTracePath sourcePath) simulation.eventRel cut.resultRel
    (cut.validCut targetState) n trace world cutEvidence
    (cutFacts.1) cutFacts.2.1 (cutFacts.2.2.trans worldAt)

/-- The lifted target path refines the actual Spec outcome it induces. This
composes the local Tier 1 step premises with the generic silent/reactive path
classification and trace observation theorem. -/
theorem liftPath_behavior_refines
    {TargetResult TargetExhaust : Type}
    (simulation : Tier1TraceSimulation evidence target)
    {states : Nat → Spec.State .bits32}
    (sourcePath : Spec.Path m policy oracle (Spec.start m entry args rt) states)
    {targetStart : target.State}
    (initial : simulation.relation (Spec.start m entry args rt) targetStart) :
    ∃ targetPath : TracePath target targetStart,
      (∀ n, simulation.relation (states n) (targetPath.states n)) ∧
      Spec.Runs m policy oracle (Spec.start m entry args rt)
        ((specTracePath sourcePath).behavior
          (Result := Spec.ObservableValue .bits32) (Exhaust := Empty)) ∧
      Behavior.Refines simulation.eventRel (fun _ _ => True) (fun _ _ _ => False)
        (targetPath.behavior (Result := TargetResult) (Exhaust := TargetExhaust))
        ((specTracePath sourcePath).behavior
          (Result := Spec.ObservableValue .bits32) (Exhaust := Empty)) := by
  obtain ⟨targetPath, related⟩ := simulation.liftPath sourcePath initial
  refine ⟨targetPath, related, specPath_runs_exact sourcePath, ?_⟩
  exact tracePaths_behavior_refines
    (TargetResult := TargetResult) (SourceResult := Spec.ObservableValue .bits32)
    (TargetExhaust := TargetExhaust) (SourceExhaust := Empty)
    targetPath (specTracePath sourcePath) simulation.eventRel
    (fun n => simulation.observes (related n))

end Tier1TraceSimulation

end Fir.Compiler.Simulation
