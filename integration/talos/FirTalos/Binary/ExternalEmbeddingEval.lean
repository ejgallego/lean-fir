module

public import FirTalos.Binary.ExternalEmbeddingLet
public import FirTalos.Binary.ExternalEmbeddingProj
public import FirTalos.Binary.ExternalEmbeddingBox
import all FirTalos.Binary.ExternalEmbeddingBox

/-! # Compatibility of source let evaluation -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name FVarId)
open FirTalos.Binary.ExternalEmbedding (unboxRhs)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

/-- One source let step preserves the relation on machine states. Invalid
source operations fail identically on both sides. -/
theorem evalLet_both {ρ : Renaming} {s t : St} {sc tc : Sc}
    (m : Spec.Module) (states : States ρ s t) (scopes : Scopes ρ sc tc)
    (d : Lean.Compiler.LCNF.LetDecl .impure) (k : Spec.Code) :
    Both Next
      (Spec.evalLet m (stickyRcPolicy .bits32) s sc d k)
      (Spec.evalLet m (stickyRcPolicy .bits32) t tc d k) := by
  unfold Spec.evalLet
  apply Both.bind (Both.refl (need (ImpureType.ofExpr? d.type)))
  intro ty ty' tyEq
  subst ty'
  cases hv : d.value with
  | lit lit =>
      simpa only [hv] using literalLet_both states scopes lit
  | erased =>
      have rhs : Both (fun a b => HeapValueRel ρ a.1 b.1 a.2 b.2)
          (pure (s.rt.heap, Value.erased)) (pure (t.rt.heap, Value.erased)) :=
        .ok ⟨ρ, Extends.refl ρ, states.rt.heap, V.erased⟩
      simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using
        (rhsContinue_both (x := d.fvarId) (ty := ty) (body := k) states scopes rhs)
  | proj _ _ _ h => cases h
  | const _ _ _ h => cases h
  | fvar x xs =>
      apply Both.bind (scopes.get x)
      intro v w values
      apply Both.bind (scopes.args xs)
      intro args args' argsRel
      exact .ok ⟨ρ, ⟨.apply values argsRel,
        .cons (.bind d.fvarId ty k scopes) states.frames, states.rt⟩⟩
  | ctor info xs _ =>
      apply Both.bind (Both.refl
        (ensure .fir (layoutFits .bits32 .leanC info && xs.size == info.size)))
      intro _ _ _
      by_cases isRef : info.isRef = true
      · simp only [ite_eq_left isRef]
        apply Both.bind (scopes.args xs)
        intro args args' argsRel
        let leftCtor : Constructor .bits32 :=
          ⟨info.cidx, args, Array.replicate info.usize none,
            Array.replicate info.ssize none⟩
        let rightCtor : Constructor .bits32 :=
          ⟨info.cidx, args', Array.replicate info.usize none,
            Array.replicate info.ssize none⟩
        have objectRel : ObjRel ρ (.ctor leftCtor) (.ctor rightCtor) :=
          .ctor ⟨rfl, argsRel, rfl, rfl⟩
        obtain ⟨σ, extension, heaps, values⟩ := Heaps.alloc states.rt.heap objectRel
        exact rhsContinue_both states scopes
          (.ok ⟨σ, extension, heaps, values⟩)
      · have notRef : info.isRef = false := by
          cases h : info.isRef <;> simp_all
        simp only [ite_eq_right isRef]
        simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using
          (tagLet_both (x := d.fvarId) (ty := ty) (body := k) states scopes info.cidx)
  | oproj i x _ =>
      simpa only [bind_assoc, pure_bind] using
        (rhsContinue_both (x := d.fvarId) (ty := ty) (body := k) states scopes
          (oproj_rhs_both scopes states.rt.heap i x))
  | uproj i x _ =>
      simpa only [bind_assoc, pure_bind] using
        (rhsContinue_both (x := d.fvarId) (ty := ty) (body := k) states scopes
          (uproj_rhs_both scopes states.rt.heap i x))
  | sproj i off x _ =>
      cases ty with
      | scalar scalarTy =>
          simpa only [bind_assoc, pure_bind] using
            (rhsContinue_both (x := d.fvarId) (ty := .scalar scalarTy) (body := k) states scopes
              (sproj_rhs_both scopes states.rt.heap i off x scalarTy))
      | _ => exact .error .invalid
  | fap f xs _ =>
      apply Both.bind (scopes.args xs)
      intro args args' argsRel
      exact .ok ⟨ρ, ⟨.call f argsRel,
        .cons (.bind d.fvarId ty k scopes) states.frames, states.rt⟩⟩
  | pap f xs _ =>
      apply Both.bind (Both.refl (need (m.program.findDecl? f)))
      intro decl decl' declEq
      subst decl'
      apply Both.bind (Both.refl (ensure .fir
        ((m.metaOf f).boxedABI && boxedABI decl && xs.size < decl.params.size)))
      intro _ _ _
      apply Both.bind (scopes.args xs)
      intro args args' argsRel
      apply Both.bind (bind_related (ρ := ρ) (base := .nil)
        (ps := decl.params.extract 0 xs.size) argsRel)
      intro _ _ _
      obtain ⟨σ, extension, heaps, values⟩ :=
        Heaps.alloc states.rt.heap (.closure f decl.params.size argsRel)
      exact rhsContinue_both states scopes
        (.ok ⟨σ, extension, heaps, values⟩)
  | reset _ _ _ =>
      change Both Next (.error .invalid) (.error .invalid)
      exact .error .invalid
  | reuse _ _ _ _ _ =>
      change Both Next (.error .invalid) (.error .invalid)
      exact .error .invalid
  | box e x _ =>
      apply Both.bind (scopes.get x)
      intro v w values
      cases values with
      | scalar value =>
          apply Both.bind (Both.refl
            (ensure .fir (ImpureType.ofExpr? e == some (.scalar value.type))))
          intro _ _ _
          exact box_both (x := d.fvarId) (ty := ty) (body := k) states scopes value
      | _ => exact .error .invalid
  | unbox x _ =>
      cases ty with
      | scalar scalarTy =>
          simpa only [unboxRhs, bind_assoc, pure_bind] using
            (rhsContinue_both (x := d.fvarId) (ty := .scalar scalarTy) (body := k) states scopes
              (unbox_both states.rt.heap scopes (.scalar scalarTy) x))
      | _ => exact .error .invalid
  | isShared x _ =>
      apply Both.bind (scopes.get x)
      intro v w values
      apply Both.bind values.needLoc
      intro i j pair
      apply Both.bind (Heaps.live states.rt.heap pair)
      intro leftCell rightCell cell
      have exclusive : leftCell.exclusive = rightCell.exclusive :=
        CellRel.exclusive cell.1
      have valueRel : V ρ
          (.scalar (.uint8 (if (stickyRcPolicy .bits32).choose leftCell then 0 else 1)))
          (.scalar (.uint8 (if (stickyRcPolicy .bits32).choose rightCell then 0 else 1))) := by
        have chooseEq : (stickyRcPolicy .bits32).choose leftCell =
            (stickyRcPolicy .bits32).choose rightCell := by
          simpa [stickyRcPolicy] using exclusive
        rw [chooseEq]
        exact .scalar _
      simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using
        (Both.map
          (continueLet_both (x := d.fvarId) (ty := ty) (body := k)
            states scopes valueRel)
          (fun _ _ next => ⟨ρ, next⟩))

end FirTalos.Binary.ExternalEmbedding
