module

public import FirTalos.Binary.ExternalEmbeddingHeap
public import FirTalos.Binary.ExternalEmbeddingMono

/-!
# Relational reference retention
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

private theorem CellRel.retain {ρ : Renaming} {c d : Cell}
    (related : CellRel ρ c d) (live : c.live = true) (n : Nat) :
    CellRel ρ (c.retain n) (d.retain n) := by
  cases c with
  | mk cobj crc cp cf cl =>
    cases d with
    | mk dobj drc dp df dl =>
      cases related with
      | mk rceq liveeq peq feq charge obj =>
        simp only at rceq liveeq peq feq
        simp only at live
        subst drc
        subst dl
        subst dp
        subst df
        subst cl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · cases cp <;> cases cf <;> by_cases saturated : 2147483647 < crc + n <;>
            simp [HeapCell.retain, maxExactRC, saturated]
        · cases cp <;> cases cf <;> by_cases saturated : 2147483647 < crc + n <;>
            simp [HeapCell.retain, maxExactRC, saturated]
        · cases cp <;> cases cf <;> by_cases saturated : 2147483647 < crc + n <;>
            simp [HeapCell.retain, maxExactRC, saturated]
        · cases cp <;> cases cf <;> by_cases saturated : 2147483647 < crc + n <;>
            simp [HeapCell.retain, maxExactRC, saturated]
        · cases cp <;> cases cf <;> by_cases saturated : 2147483647 < crc + n <;>
            simpa [HeapCell.retain, maxExactRC, saturated] using charge
        · intro retainedLive
          cases cp <;> cases cf <;> by_cases saturated : 2147483647 < crc + n <;>
            simpa [HeapCell.retain, maxExactRC, saturated] using obj rfl

/-- Retaining a related value either fails on both sides or preserves the
heap correspondence. -/
theorem retains_both {ρ : Renaming} {h k : H} {v w : Val}
    (heaps : Heaps ρ h k) (values : V ρ v w) (n : Nat) (check : Bool) :
    Both (Heaps ρ) (Spec.retains h v n check) (Spec.retains k w n check) := by
  cases values with
  | erased =>
      by_cases positive : n > 0
      · have positiveBool : decide (n > 0) = true := by simp [positive]
        cases check with
        | false =>
            simp [Spec.retains, Spec.ensure, positiveBool]
            exact .error .invalid
        | true =>
            simp [Spec.retains, Spec.ensure, positiveBool]
            exact .ok heaps
      · have positiveBool : decide (n > 0) = false := by simp [positive]
        simp [Spec.retains, Spec.ensure, positiveBool]
        exact .error .invalid
  | scalar value =>
      by_cases positive : n > 0
      · have positiveBool : decide (n > 0) = true := by simp [positive]
        simp [Spec.retains, Spec.ensure, positiveBool]
        exact .error .invalid
      · have positiveBool : decide (n > 0) = false := by simp [positive]
        simp [Spec.retains, Spec.ensure, positiveBool]
        exact .error .invalid
  | tagged tag bound =>
      by_cases positive : n > 0
      · have positiveBool : decide (n > 0) = true := by simp [positive]
        cases check with
        | false =>
            simp [Spec.retains, Spec.ensure, positiveBool]
            exact .error .invalid
        | true =>
            simp [Spec.retains, Spec.ensure, positiveBool]
            exact .ok heaps
      · have positiveBool : decide (n > 0) = false := by simp [positive]
        simp [Spec.retains, Spec.ensure, positiveBool]
        exact .error .invalid
  | @heap i j pair =>
      by_cases positive : n > 0
      · have positiveBool : decide (n > 0) = true := by simp [positive]
        simp [Spec.retains, Spec.ensure, positiveBool]
        exact Both.bind (heaps.live pair) (by
          intro c d related
          exact .ok (heaps.set pair (CellRel.retain related.1 related.2 n)))
      · have positiveBool : decide (n > 0) = false := by simp [positive]
        simp [Spec.retains, Spec.ensure, positiveBool]
        exact .error .invalid

end FirTalos.Binary.ExternalEmbedding
