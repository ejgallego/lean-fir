module

public import FirTalos.Binary.ExternalEmbeddingMono
public import FirTalos.Binary.ExternalEmbeddingAlloc

/-!
# Shared helpers for source let evaluation

Literal evaluation either preserves both heaps or appends one related
literal object. The binder continuation can then reuse the resulting value
and heap relations.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalEmbedding

open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

abbrev HeapValueRel (ρ : Renaming) (h : H) (k : H) (v : Val) (w : Val) : Prop :=
  ∃ σ, Extends ρ σ ∧ Heaps σ h k ∧ V σ v w

/-- Literals preserve equal scalar values, and pair any allocated cells. -/
theorem literal_both {ρ : Renaming} {h k : H} (heaps : Heaps ρ h k)
    (lit : Lean.Compiler.LCNF.LitValue) :
    Both (fun x y => HeapValueRel ρ x.1 y.1 x.2 y.2)
      (Spec.literal h lit) (Spec.literal k lit) := by
  cases lit with
  | nat n =>
      by_cases fits : n ≤ WordSize.bits32.maxTaggedPayload
      have fitsC : n ≤ Fir.Wasm.Concrete.maxImmediatePayload := by
        simpa [WordSize.bits32] using fits
      · have left : Spec.literal h (.nat n) =
            .ok (h, .object (.tagged n fitsC)) := by
              simp [Spec.literal, fitsC, Spec.tag, Bind.bind, Except.bind, Pure.pure, Except.pure]
        have right : Spec.literal k (.nat n) =
            .ok (k, .object (.tagged n fitsC)) := by
              simp [Spec.literal, fitsC, Spec.tag, Bind.bind, Except.bind, Pure.pure, Except.pure]
        rw [left, right]
        exact .ok ⟨ρ, Extends.refl ρ, heaps, .tagged n fitsC⟩
      · obtain ⟨σ, ext, nextHeaps, value⟩ := Heaps.alloc heaps (.natural n)
        have notFitsC : ¬ n ≤ Fir.Wasm.Concrete.maxImmediatePayload := by
          simpa [WordSize.bits32] using fits
        have left : Spec.literal h (.nat n) = .ok (Spec.alloc h (.natural n)) := by
          simp [Spec.literal, notFitsC, Pure.pure, Except.pure]
        have right : Spec.literal k (.nat n) = .ok (Spec.alloc k (.natural n)) := by
          simp [Spec.literal, notFitsC, Pure.pure, Except.pure]
        rw [left, right]
        exact .ok ⟨σ, ext, nextHeaps, value⟩
  | str s =>
      obtain ⟨σ, ext, nextHeaps, value⟩ := Heaps.alloc heaps (.string s)
      have left : Spec.literal h (.str s) = .ok (Spec.alloc h (.string s)) := by
        simp [Spec.literal, Pure.pure, Except.pure]
      have right : Spec.literal k (.str s) = .ok (Spec.alloc k (.string s)) := by
        simp [Spec.literal, Pure.pure, Except.pure]
      rw [left, right]
      exact .ok ⟨σ, ext, nextHeaps, value⟩
  | uint8 v =>
      simp [Spec.literal, Pure.pure, Except.pure]
      exact .ok ⟨ρ, Extends.refl ρ, heaps, .scalar (.uint8 v)⟩
  | uint16 v =>
      simp [Spec.literal, Pure.pure, Except.pure]
      exact .ok ⟨ρ, Extends.refl ρ, heaps, .scalar (.uint16 v)⟩
  | uint32 v =>
      simp [Spec.literal, Pure.pure, Except.pure]
      exact .ok ⟨ρ, Extends.refl ρ, heaps, .scalar (.uint32 v)⟩
  | uint64 v =>
      simp [Spec.literal, Pure.pure, Except.pure]
      exact .ok ⟨ρ, Extends.refl ρ, heaps, .scalar (.uint64 v)⟩
  | usize v =>
      simp [Spec.literal, Pure.pure, Except.pure]
      exact .ok ⟨ρ, Extends.refl ρ, heaps, .scalar (.usize (BitVec.ofNat 32 v.toNat))⟩

end FirTalos.Binary.ExternalEmbedding
