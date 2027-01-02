module

public import FirTalos.Binary.ExternalEmbeddingApply
public import FirTalos.Binary.ExternalEmbeddingStep

/-! # Advancing through a closure call

Only successful executions have to transfer. The right run can have a
larger traversal bound for releasing the closure. Each preceding check
depends only on the function and the related argument arrays.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding
open Lean (Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

private def More {α β : Type} (R : α → β → Prop) (x : Exec α) (y : Exec β) :=
  ∀ u, x = .ok u → ∃ v, y = .ok v ∧ R u v

private theorem More.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {x : Exec α} {y : Exec β} {f : α → Exec γ} {g : β → Exec δ}
    (pair : Both R x y) (next : ∀ u v, R u v → More S (f u) (g v)) :
    More S (x >>= f) (y >>= g) := by
  cases pair with
  | ok eq => exact next _ _ eq
  | error => intro _ h; contradiction

private theorem More.invalid {y : Exec St} : More Next (.error .invalid) y := by
  intro _ h
  contradiction

private def resume (s : St) (i : Location) (c : Cell) (f : Name) (arity : Nat)
    (fixed xs : Array Val) : Exec St := do
  let all := fixed ++ xs
  let h ← if c.exclusive then
      pure (s.rt.heap.setIfInBounds i { c with live := false, rc := 0 })
    else do
      let h ← fixed.foldlM (fun h x => retains h x) s.rt.heap
      release h (.object (.heap i))
  if all.size < arity then
    let (heap, w) := alloc h (.closure f arity all)
    return { s with control := .ret w, rt.heap := heap }
  let frames := if arity < all.size then .apply (all.extract arity all.size) :: s.frames
    else s.frames
  return { s with control := .call f (all.extract 0 arity), frames, rt.heap := h }

private theorem resume_eq (s : St) (i : Location) (c : Cell) (f : Name) (arity : Nat)
    (fixed xs : Array Val) :
    resume s i c f arity fixed xs =
      (applyOwnership s.rt.heap i c fixed >>= fun h => .ok (applyFinish s f arity (fixed ++ xs) h)) := by
  unfold resume applyOwnership
  by_cases short : (fixed ++ xs).size < arity <;> cases exclusive : c.exclusive <;>
    simp only [short, ↓reduceIte, Bool.false_eq_true, applyFinish, bind_assoc,
      pure, Except.pure]

private theorem closure_more {ρ : Renaming} {s t : St}
    (m : Spec.Module) (st : States ρ s t) {i j : Location} {xs ys : Array Val}
    (pair : ρ.pairs i j) (args : Vs ρ xs ys) :
    More Next (Spec.applyClosure m s (.object (.heap i)) xs)
      (Spec.applyClosure m t (.object (.heap j)) ys) := by
  unfold Spec.applyClosure
  apply More.bind (st.rt.heap.live pair)
  rintro ⟨p, rc, pers, frozen, alive⟩ ⟨q, rc', pers', frozen', alive'⟩ ⟨cells, live⟩
  have shapes : ObjRel ρ p q := cells.obj live
  cases shapes with
  | closure f arity fixed =>
    rename_i us vs
    apply More.bind (Both.refl (need (m.program.findDecl? f)))
    rintro a b rfl
    have empty : xs.isEmpty = ys.isEmpty := by simp [Array.isEmpty, args.1]
    apply More.bind (R := Eq)
    · rw [empty, fixed.1]
      exact .refl _
    intro _ _ _
    have all := Vs.append fixed args
    have checks := bind_related (ρ := ρ) .nil (ps := a.params.extract 0 (us ++ xs).size)
      (Vs.extract all 0 arity)
    apply More.bind (R := Envs ρ)
    · rw [← all.1]
      exact checks
    intro _ _ _
    change More Next
      (resume s i ⟨.closure f arity us, rc, pers, frozen, alive⟩ f arity us xs)
      (resume t j ⟨.closure f arity vs, rc', pers', frozen', alive'⟩ f arity vs ys)
    rw [resume_eq, resume_eq]
    intro s' ok
    obtain ⟨h, source, finish⟩ := Spec.bind_ok ok
    cases finish
    obtain ⟨k, target, heaps⟩ := applyOwnership_more st.rt.heap pair cells fixed source
    obtain ⟨σ, _, more⟩ := applyFinish_more (f := f) st heaps all arity
    rw [target]
    exact ⟨_, rfl, σ, more⟩
  | _ => exact More.invalid

theorem apply_more {ρ : Renaming} {s t s' : St} (m : Spec.Module)
    (st : States ρ s t) {v w : Val} {xs ys : Array Val}
    (value : V ρ v w) (args : Vs ρ xs ys)
    (run : Spec.applyClosure m s v xs = .ok s') :
    ∃ t', Spec.applyClosure m t w ys = .ok t' ∧ Next s' t' := by
  cases value with
  | heap pair => exact closure_more m st pair args _ run
  | _ => contradiction

end FirTalos.Binary.ExternalEmbedding
