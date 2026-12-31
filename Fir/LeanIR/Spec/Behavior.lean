module

public import Fir.LeanIR.Spec.Step

/-! Public observation. Infinite raw traces need a separate finite-prefix
case. If every later call is private, execution silently diverges at the
world following the last public event (or the initial world if none).
Private calls cannot change the world, by the external transition rule. -/

@[expose] public section
namespace Fir.LeanIR.Spec

open Classical
noncomputable section
variable {a : WordSize} {m : Module} {f : Nat → Event a}

def InfinitelyPublic (m : Module) (f : Nat → Event a) : Prop :=
  ∀ n, ∃ i, n ≤ i ∧ isPublic m (f i)

theorem leastExists {p : Nat → Prop} (h : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : ∃ j, j < i ∧ p j
    · obtain ⟨j,lt,hj⟩ := e; exact ih j lt hj
    exact ⟨i,hi,fun j pj => Nat.le_of_not_gt fun lt => e ⟨j,lt,pj⟩⟩

def nextPublic (inf : InfinitelyPublic m f) (start : Nat) := (leastExists (inf start)).choose

theorem nextPublic_spec (inf : InfinitelyPublic m f) (start : Nat) :
    (start ≤ nextPublic inf start ∧ isPublic m (f (nextPublic inf start))) ∧
      ∀ j, start ≤ j ∧ isPublic m (f j) → nextPublic inf start ≤ j :=
  (leastExists (inf start)).choose_spec

def publicIndex (inf : InfinitelyPublic m f) : Nat → Nat
  | 0 => nextPublic inf 0
  | n+1 => nextPublic inf (publicIndex inf n + 1)

theorem publicIndex_visible (inf : InfinitelyPublic m f) (n : Nat) :
    isPublic m (f (publicIndex inf n)) := by
  cases n <;> rw [publicIndex] <;> exact (nextPublic_spec inf _).1.2

theorem publicIndex_strict (inf : InfinitelyPublic m f) (n : Nat) :
    publicIndex inf n < publicIndex inf (n+1) := by
  rw [publicIndex]; exact (nextPublic_spec inf _).1.1

theorem publicIndex_complete (inf : InfinitelyPublic m f) {i : Nat}
    (vis : isPublic m (f i)) : ∃ n, publicIndex inf n = i := by
  have unbounded (n : Nat) : n ≤ publicIndex inf n := by
    induction n with
    | zero => omega
    | succ k ih => have := publicIndex_strict inf k; omega
  obtain ⟨n,ge,minimal⟩ := leastExists (p := fun n => i ≤ publicIndex inf n) ⟨i,unbounded i⟩
  refine ⟨n,Nat.le_antisymm ?_ ge⟩
  cases n with
  | zero => exact (nextPublic_spec inf 0).2 i ⟨Nat.zero_le _,vis⟩
  | succ n =>
    have lt : publicIndex inf n < i :=
      Nat.lt_of_not_ge fun le => Nat.not_succ_le_self n (minimal n le)
    exact (nextPublic_spec inf _).2 i ⟨lt,vis⟩

def PrivateTail (m : Module) (f : Nat → Event a) (cut : Nat) : Prop :=
  ∀ i, cut ≤ i → isPublic m (f i) = false

theorem finitePublic {m : Module} (fin : ¬ InfinitelyPublic m f) :
    ∃ cut, PrivateTail m f cut := by
  unfold InfinitelyPublic at fin
  simp only [not_forall] at fin
  obtain ⟨n,h⟩ := fin
  exact ⟨n,fun i hi => Bool.eq_false_iff.mpr fun e => h ⟨i,hi,e⟩⟩

def publicPrefix (m : Module) (f : Nat → Event a) (cut : Nat) :=
  publicTrace m (Array.ofFn fun i : Fin cut => f i)

def worldAt (initial : Nat) (f : Nat → Event a) : Nat → Nat
  | 0 => initial
  | n+1 => (f n).worldAfter

/-- The initial world is needed for an infinite stream with no public event. -/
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

theorem publicBehavior_reacts {R X : Type} (initial : Nat) (inf : InfinitelyPublic m f) :
    publicBehavior (R := R) (X := X) m initial (.reacts f) =
      .reacts (fun n => f (publicIndex inf n)) := by simp [publicBehavior,inf]

theorem publicBehavior_silent {R X : Type} (initial : Nat) (fin : ¬ InfinitelyPublic m f) :
    ∃ cut, PrivateTail m f cut ∧ (∀ k, PrivateTail m f k → cut ≤ k) ∧
      publicBehavior (R := R) (X := X) m initial (.reacts f) =
        .silentDiverges (publicPrefix m f cut) (worldAt initial f cut) := by
  let e := leastExists (finitePublic fin)
  exact ⟨e.choose,e.choose_spec.1,e.choose_spec.2,by simp [publicBehavior,fin]⟩

end
end Fir.LeanIR.Spec
