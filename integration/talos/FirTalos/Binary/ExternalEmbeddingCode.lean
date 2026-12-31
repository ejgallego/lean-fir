module

public import FirTalos.Binary.ExternalEmbeddingHeap
public import FirTalos.Binary.ExternalEmbeddingRead
public import FirTalos.Binary.ExternalEmbeddingEnv

/-! # Source code transitions under heap extension -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

variable {ρ : Renaming} {s t : St} {a b : Sc}

theorem code_next (st : States ρ s t) (sc : Scopes ρ a b) {h k : H}
    (heaps : Heaps ρ h k) (body : Spec.Code) :
    Next { s with rt.heap := h, control := .code a body }
      { t with rt.heap := k, control := .code b body } :=
  ⟨ρ, .code body sc, st.frames, heaps, st.rt.globals, st.rt.world, st.rt.trace⟩

theorem jp_both (m : Spec.Module) (st : States ρ s t) (sc : Scopes ρ a b)
    (d : Lean.Compiler.LCNF.FunDecl .impure) (k : Spec.Code) :
    Both Next (runCode m (stickyRcPolicy .bits32) s a (.jp d k))
      (runCode m (stickyRcPolicy .bits32) t b (.jp d k)) := by
  exact .ok ⟨ρ, .code k ⟨sc.env, .cons sc.env sc.joins sc.joins, sc.result⟩, st.frames, st.rt⟩

theorem return_both (m : Spec.Module) (st : States ρ s t) (sc : Scopes ρ a b)
    (x : FVarId) :
    Both Next (runCode m (stickyRcPolicy .bits32) s a (.return x))
      (runCode m (stickyRcPolicy .bits32) t b (.return x)) := by
  simp only [runCode, sc.result]
  refine (sc.get x).bind ?_
  intro v w rel
  cases b.result with
  | none => exact .ok ⟨ρ, .ret _ rel, st.frames, st.rt⟩
  | some ty =>
    refine (rel.checked ty).bind ?_
    intro l r vals
    exact .ok ⟨ρ, .ret _ vals, st.frames, st.rt⟩

theorem cases_both (m : Spec.Module) (st : States ρ s t) (sc : Scopes ρ a b)
    (cs : Lean.Compiler.LCNF.Cases .impure) :
    Both Next (runCode m (stickyRcPolicy .bits32) s a (.cases cs))
      (runCode m (stickyRcPolicy .bits32) t b (.cases cs)) := by
  simp only [runCode]
  refine (sc.get cs.discr).bind ?_
  intro v w vals
  refine (st.rt.heap.discriminator v w vals).bind ?_
  rintro i _ rfl
  refine (Both.refl _).bind ?_
  rintro alt _ rfl
  have isRef : v.loc?.isSome = w.loc?.isSome := by cases vals <;> rfl
  rw [isRef]
  cases alt <;>
    repeat' first
      | exact Both.ok (code_next st sc st.rt.heap _)
      | (refine (Both.refl _).bind ?_; intro _ _ _)
      | split

theorem del_both (m : Spec.Module) (st : States ρ s t) (sc : Scopes ρ a b)
    (x : FVarId) (body : Spec.Code) :
    Both Next (runCode m (stickyRcPolicy .bits32) s a (.del x body))
      (runCode m (stickyRcPolicy .bits32) t b (.del x body)) := by
  simp only [runCode]
  refine (sc.get x).bind ?_
  intro v w vals
  cases vals with
  | erased => exact .ok (code_next st sc st.rt.heap body)
  | scalar | tagged => exact .error .invalid
  | heap pair =>
    refine (st.rt.heap.live pair).bind ?_
    rintro l r ⟨cells, alive⟩
    have objects := cells.obj alive
    generalize left : l.object = u at objects ⊢
    generalize right : r.object = v at objects ⊢
    cases objects with
    | ctor fields =>
      rw [cells.exclusive]
      refine (Both.refl _).bind ?_
      intro _ _ _
      rw [← left, ← right]
      exact .ok (code_next st sc (st.rt.heap.set pair
        (c := { l with rc := 0, live := false }) (d := { r with rc := 0, live := false })
        ⟨rfl, rfl, cells.persistent, cells.frozen, cells.charge, by intro h; contradiction⟩) body)
    | _ => exact .error .invalid

end FirTalos.Binary.ExternalEmbedding
