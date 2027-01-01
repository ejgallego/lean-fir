module

public import FirTalos.Binary.ExternalEmbeddingLet
public import FirTalos.Binary.ExternalEmbeddingRead

/-! # Relational source reads for object and scalar projections -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

abbrev ProjectionResult (ρ : Renaming) :=
  fun a b : H × Val => HeapValueRel ρ a.1 b.1 a.2 b.2

theorem Ctor.objectField {ρ : Renaming} {c d : Constructor .bits32}
    (rel : Ctor ρ c d) (i : Nat) :
    Both (V ρ) (need c.objectFields[i]?) (need d.objectFields[i]?) := by
  by_cases leftBound : i < c.objectFields.size
  · have rightBound : i < d.objectFields.size := by
      simpa [rel.fields.1] using leftBound
    have fieldRel := rel.fields.2 i leftBound rightBound
    rw [Array.getElem?_eq_getElem leftBound,
      Array.getElem?_eq_getElem rightBound]
    exact .ok fieldRel
  · have rightBound : ¬ i < d.objectFields.size := by
      intro bound
      apply leftBound
      simpa [rel.fields.1] using bound
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt leftBound),
      Array.getElem?_eq_none (Nat.le_of_not_lt rightBound)]
    exact .error .invalid

theorem oproj_rhs_both {ρ : Renaming} {sc tc : Sc} {h k : H}
    (scopes : Scopes ρ sc tc) (heaps : Heaps ρ h k) (i : Nat) (x : FVarId) :
    Both (ProjectionResult ρ)
      (do
        let value ← sc.get x
        let ctor ← Spec.ctorAt h value
        pure (h, ← need ctor.objectFields[i]?))
      (do
        let value ← tc.get x
        let ctor ← Spec.ctorAt k value
        pure (k, ← need ctor.objectFields[i]?)) := by
  refine (scopes.get x).bind ?_
  intro left right values
  refine (heaps.ctorAt values).bind ?_
  intro leftCtor rightCtor ctors
  exact (Ctor.objectField ctors i).bind fun leftField rightField relation =>
    .ok ⟨ρ, Extends.refl ρ, heaps, relation⟩

theorem uproj_rhs_both {ρ : Renaming} {sc tc : Sc} {h k : H}
    (scopes : Scopes ρ sc tc) (heaps : Heaps ρ h k) (i : Nat) (x : FVarId) :
    Both (ProjectionResult ρ)
      (do
        let ctor ← Spec.ctorAt h (← sc.get x)
        let slot ← ctor.usizeIndex i
        pure (h, .scalar (.usize (← need (← need ctor.usizeFields[slot]?)))) )
      (do
        let ctor ← Spec.ctorAt k (← tc.get x)
        let slot ← ctor.usizeIndex i
        pure (k, .scalar (.usize (← need (← need ctor.usizeFields[slot]?)))) ) := by
  refine (scopes.get x).bind ?_
  intro left right values
  refine (heaps.ctorAt values).bind ?_
  intro leftCtor rightCtor ctors
  refine (Ctor.usizeIndex ctors i).bind ?_
  intro leftSlot rightSlot sameSlot
  cases sameSlot
  have fieldsEq : leftCtor.usizeFields[leftSlot]? = rightCtor.usizeFields[leftSlot]? := by
    rw [← ctors.usize]
  cases fieldAt : leftCtor.usizeFields[leftSlot]? with
  | none =>
      have rightNone : rightCtor.usizeFields[leftSlot]? = none := by
        rw [← fieldsEq]
        exact fieldAt
      simp [rightNone, need, Bind.bind, Except.bind]
      exact .error .invalid
  | some field =>
      have rightSome : rightCtor.usizeFields[leftSlot]? = some field := by
        rw [← fieldsEq]
        exact fieldAt
      cases field with
      | none =>
          simp [rightSome, need, Bind.bind, Except.bind]
          exact .error .invalid
      | some value =>
          simp [rightSome, need, Bind.bind, Except.bind, pure, Except.pure]
          exact .ok ⟨ρ, Extends.refl ρ, heaps, .scalar (.usize value)⟩

theorem sproj_rhs_both {ρ : Renaming} {sc tc : Sc} {h k : H}
    (scopes : Scopes ρ sc tc) (heaps : Heaps ρ h k)
    (i off : Nat) (x : FVarId) (ty : ScalarType) :
    Both (ProjectionResult ρ)
      (do
        let ctor ← Spec.ctorAt h (← sc.get x)
        pure (h, .scalar (← ctor.read i off ty)))
      (do
        let ctor ← Spec.ctorAt k (← tc.get x)
        pure (k, .scalar (← ctor.read i off ty))) := by
  refine (scopes.get x).bind ?_
  intro left right values
  refine (heaps.ctorAt values).bind ?_
  intro leftCtor rightCtor ctors
  refine (Ctor.read ctors i off ty).bind ?_
  intro leftValue rightValue sameValue
  cases sameValue
  exact .ok ⟨ρ, Extends.refl ρ, heaps, .scalar leftValue⟩

end FirTalos.Binary.ExternalEmbedding
