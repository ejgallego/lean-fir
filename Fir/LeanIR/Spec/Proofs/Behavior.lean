module

public import Fir.LeanIR.Spec.Behavior

/-!
# Public behavior of an infinite run

`publicIndex` lists exactly the public events, in order. The last two theorems
describe the two cases of `publicBehavior` for infinitely many calls.
-/

@[expose] public section
namespace Fir.LeanIR.Spec

open Classical
variable {a : WordSize} {m : Module} {f : Nat → Event a}

theorem nextPublic_spec (inf : InfinitelyPublic m f) (start : Nat) :
    (start ≤ nextPublic inf start ∧ isPublic m (f (nextPublic inf start))) ∧
      ∀ j, start ≤ j ∧ isPublic m (f j) → nextPublic inf start ≤ j :=
  (leastExists (inf start)).choose_spec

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

theorem publicBehavior_reacts {R X : Type} (initial : Nat) (inf : InfinitelyPublic m f) :
    publicBehavior (R := R) (X := X) m initial (.reacts f) =
      .reacts (fun n => f (publicIndex inf n)) := by simp [publicBehavior,inf]

theorem publicBehavior_silent {R X : Type} (initial : Nat) (fin : ¬ InfinitelyPublic m f) :
    ∃ cut, PrivateTail m f cut ∧ (∀ k, PrivateTail m f k → cut ≤ k) ∧
      publicBehavior (R := R) (X := X) m initial (.reacts f) =
        .silentDiverges (publicPrefix m f cut) (worldAt initial f cut) := by
  let e := leastExists (finitePublic fin)
  exact ⟨e.choose,e.choose_spec.1,e.choose_spec.2,by simp [publicBehavior,fin]⟩

end Fir.LeanIR.Spec
