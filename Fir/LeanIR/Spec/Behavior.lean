module

public import Fir.LeanIR.Spec.Step

/-!
# Public behavior

The trace of a run has every external call. `publicBehavior` keeps the public ones.
An infinite run can have infinitely many calls of which only finitely many are public.
It then counts as silent divergence, in the world after the last public call, or the
initial world if there is none. Private calls cannot change the world (`ask`).

`Spec/Proofs/Behavior.lean` shows that `publicIndex` lists exactly the public events.
-/

@[expose] public section
namespace Fir.LeanIR.Spec

open Classical
noncomputable section
variable {a : WordSize} {m : Module} {f : Nat → Event a}

/-- Infinitely many events are public. -/
def InfinitelyPublic (m : Module) (f : Nat → Event a) : Prop :=
  ∀ n, ∃ i, n ≤ i ∧ isPublic m (f i)

/-- A property that holds somewhere has a least witness. -/
theorem leastExists {p : Nat → Prop} (h : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : ∃ j, j < i ∧ p j
    · obtain ⟨j,lt,hj⟩ := e; exact ih j lt hj
    exact ⟨i,hi,fun j pj => Nat.le_of_not_gt fun lt => e ⟨j,lt,pj⟩⟩

/-- The first public event from `start` on. -/
def nextPublic (inf : InfinitelyPublic m f) (start : Nat) := (leastExists (inf start)).choose

/-- The position of the public event number `n`. -/
def publicIndex (inf : InfinitelyPublic m f) : Nat → Nat
  | 0 => nextPublic inf 0
  | n+1 => nextPublic inf (publicIndex inf n + 1)

/-- All events from `cut` on are private. -/
def PrivateTail (m : Module) (f : Nat → Event a) (cut : Nat) : Prop :=
  ∀ i, cut ≤ i → isPublic m (f i) = false

theorem finitePublic {m : Module} (fin : ¬ InfinitelyPublic m f) :
    ∃ cut, PrivateTail m f cut := by
  unfold InfinitelyPublic at fin
  simp only [not_forall] at fin
  obtain ⟨n,h⟩ := fin
  exact ⟨n,fun i hi => Bool.eq_false_iff.mpr fun e => h ⟨i,hi,e⟩⟩

/-- The public events before `cut`. -/
def publicPrefix (m : Module) (f : Nat → Event a) (cut : Nat) :=
  publicTrace m (Array.ofFn fun i : Fin cut => f i)

/-- The world after the first `n` events. -/
def worldAt (initial : Nat) (f : Nat → Event a) : Nat → Nat
  | 0 => initial
  | n+1 => (f n).worldAfter

/-- The behavior with only its public events. -/
def publicBehavior {R X : Type} (m : Module) (initial : Nat) :
    Fir.Compiler.Behavior (Event a) R X → Fir.Compiler.Behavior (Event a) R X
  | .terminates tr w v => .terminates (publicTrace m tr) w v
  | .definedFail tr w e => .definedFail (publicTrace m tr) w e
  | .goesWrong tr => .goesWrong (publicTrace m tr)
  | .exhausted tr w e => .exhausted (publicTrace m tr) w e
  | .silentDiverges tr w => .silentDiverges (publicTrace m tr) w
  | .reacts f =>
    if inf : InfinitelyPublic m f then .reacts (fun n => f (publicIndex inf n))
    else
      let cut := (leastExists (finitePublic inf)).choose
      .silentDiverges (publicPrefix m f cut) (worldAt initial f cut)

end
end Fir.LeanIR.Spec
