module

public import FirTalos.Binary.ExternalEmbeddingLetBasics
public import FirTalos.Binary.ExternalEmbeddingEnv

/-!
# Compatibility of source let evaluation

Each source let operation either agrees on its result and preserves the
related heap prefix, or allocates one corresponding object. The binder
continuation carries the relation to the next code state.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

theorem Both.map {α β : Type} {R S : α → β → Prop} {x : Exec α} {y : Exec β}
    (related : Both R x y) (map : ∀ a b, R a b → S a b) : Both S x y := by
  cases related with
  | ok value => exact .ok (map _ _ value)
  | error e => exact .error e

/-- Related values either have paired heap locations or both fail the
location requirement. -/
theorem V.needLoc {ρ : Renaming} {v w : Val} (values : V ρ v w) :
    Both (fun i j => ρ.pairs i j) (need v.loc?) (need w.loc?) := by
  cases values with
  | erased => exact .error .invalid
  | scalar => exact .error .invalid
  | tagged => exact .error .invalid
  | heap pair => exact .ok pair

/-- Returning from an evaluation into a binder preserves related frames,
runtime data, and the scope environment. -/
theorem continueLet_both {ρ : Renaming} {s t : St} {sc tc : Sc}
    {x : FVarId} {ty : ImpureType} {body : Code} {v w : Val}
    (states : States ρ s t) (scopes : Scopes ρ sc tc) (values : V ρ v w) :
    Both (States ρ)
      (Spec.continueLet s sc x ty body v)
      (Spec.continueLet t tc x ty body w) := by
  unfold Spec.continueLet
  apply Both.bind (V.checked values ty)
  intro left right related
  have scopes' :
      Scopes ρ { sc with env := (x, left) :: sc.env }
        { tc with env := (x, right) :: tc.env } := by
    exact ⟨.cons ⟨rfl, related⟩ scopes.env, scopes.joins, scopes.result⟩
  exact .ok ⟨.code body scopes', states.frames, states.rt⟩

/-- Append a heap result to a related state, then continue through its binder. -/
theorem finishLet_both {ρ σ : Renaming} {s t : St} {sc tc : Sc}
    {h k : H} {x : FVarId} {ty : ImpureType} {body : Code} {v w : Val}
    (states : States ρ s t) (scopes : Scopes ρ sc tc)
    (extension : Extends ρ σ) (heaps : Heaps σ h k) (values : V σ v w) :
    Both Next
      (Spec.continueLet { s with rt.heap := h } sc x ty body v)
      (Spec.continueLet { t with rt.heap := k } tc x ty body w) := by
  have state' : States σ { s with rt.heap := h } { t with rt.heap := k } := by
    refine ⟨states.control.mono extension,
      Pairs.mono (fun _ _ frame => Frames.mono frame extension) states.frames, ?_⟩
    exact ⟨heaps, Globals.mono states.rt.globals extension, states.rt.world, states.rt.trace⟩
  have scopes' := Scopes.mono scopes extension
  exact Both.map (continueLet_both state' scopes' values)
    (fun _ _ related => ⟨σ, related⟩)

/-- A related object allocated on each side extends the current heap
correspondence and then resumes the binder. -/
theorem allocatedLet_both {ρ : Renaming} {s t : St} {sc tc : Sc}
    {x : FVarId} {ty : ImpureType} {body : Code} {a b : Obj}
    (states : States ρ s t) (scopes : Scopes ρ sc tc) (objects : ObjRel ρ a b) :
    Both Next
      (Spec.continueLet { s with rt.heap := (Spec.alloc s.rt.heap a).1 }
        sc x ty body (Spec.alloc s.rt.heap a).2)
      (Spec.continueLet { t with rt.heap := (Spec.alloc t.rt.heap b).1 }
        tc x ty body (Spec.alloc t.rt.heap b).2) := by
  obtain ⟨σ, extension, heaps, values⟩ := Heaps.alloc states.rt.heap objects
  exact finishLet_both states scopes extension heaps values

/-- Literal results, including their optional heap allocation, resume the
same related continuation. -/
theorem literalLet_both {ρ : Renaming} {s t : St} {sc tc : Sc}
    {x : FVarId} {ty : ImpureType} {body : Code} (states : States ρ s t)
    (scopes : Scopes ρ sc tc) (lit : Lean.Compiler.LCNF.LitValue) :
    Both Next
      (Spec.literal s.rt.heap lit >>= fun hv =>
        Spec.continueLet { s with rt.heap := hv.1 } sc x ty body hv.2)
      (Spec.literal t.rt.heap lit >>= fun hv =>
        Spec.continueLet { t with rt.heap := hv.1 } tc x ty body hv.2) := by
  apply Both.bind (literal_both states.rt.heap lit)
  intro left right related
  rcases related with ⟨σ, extension, heaps, values⟩
  exact finishLet_both states scopes extension heaps values

/-- A tag operation is either the same immediate value or invalid on both
heaps. -/
theorem tag_both {ρ : Renaming} (n : Nat) :
    Both (V ρ) (Spec.tag (a := .bits32) n) (Spec.tag (a := .bits32) n) := by
  have maxEq : WordSize.bits32.maxTaggedPayload = Fir.Wasm.Concrete.maxImmediatePayload := by
    decide
  by_cases fits : n ≤ WordSize.bits32.maxTaggedPayload
  · have fitsC : n ≤ Fir.Wasm.Concrete.maxImmediatePayload := by simpa [maxEq] using fits
    have tagged : Spec.tag (a := .bits32) n = .ok (.object (.tagged n fits)) := by
      simp [Spec.tag, fitsC]
    rw [tagged]
    exact .ok (.tagged n fits)
  · have notFitsC : ¬ n ≤ Fir.Wasm.Concrete.maxImmediatePayload := by
      simpa [maxEq] using fits
    have invalid : Spec.tag (a := .bits32) n = .error .invalid := by
      simp [Spec.tag, notFitsC]
    rw [invalid]
    exact .error .invalid

/-- A tagged result resumes the same continuation without changing either
heap. -/
theorem tagLet_both {ρ : Renaming} {s t : St} {sc tc : Sc}
    {x : FVarId} {ty : ImpureType} {body : Code} (states : States ρ s t)
    (scopes : Scopes ρ sc tc) (n : Nat) :
    Both Next
      (Spec.tag (a := .bits32) n >>= fun v => Spec.continueLet s sc x ty body v)
      (Spec.tag (a := .bits32) n >>= fun v => Spec.continueLet t tc x ty body v) := by
  apply Both.bind (tag_both n)
  intro v w values
  exact Both.map (continueLet_both states scopes values) (fun _ _ related => ⟨ρ, related⟩)

/-- Continue any related RHS result through the checked binder. -/
theorem rhsContinue_both {ρ : Renaming} {s t : St} {sc tc : Sc}
    {x : FVarId} {ty : ImpureType} {body : Code}
    {left right : Exec (H × Val)}
    (states : States ρ s t) (scopes : Scopes ρ sc tc)
    (results : Both (fun a b => HeapValueRel ρ a.1 b.1 a.2 b.2) left right) :
    Both Next
      (left >>= fun hv => Spec.continueLet { s with rt.heap := hv.1 } sc x ty body hv.2)
      (right >>= fun hv => Spec.continueLet { t with rt.heap := hv.1 } tc x ty body hv.2) := by
  apply Both.bind results
  intro leftResult rightResult related
  rcases related with ⟨σ, extension, heaps, values⟩
  exact finishLet_both states scopes extension heaps values

end FirTalos.Binary.ExternalEmbedding
