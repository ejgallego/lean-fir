module

public import FirTalos.Binary.ExternalEmbeddingInit
public import FirTalos.Binary.ExternalEmbeddingApplyEnd
public import Fir.LeanIR.Spec.Proofs.Closure

/-! # Initialization and closure-application source transitions -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

variable {m : Spec.Module} {src other : ExternalOracle .bits32}
  {ρ : Renaming} {s t : St}

/-- A successful initializer transition transfers the selected initializer
and its erased arguments across the value relation. -/
theorem init_step {names : List Name} {entry : Name} {xs ys : Array Val}
    (st : States ρ s t) (args : Vs ρ xs ys)
    (left : s.control = .initialize names entry xs)
    (right : t.control = .initialize names entry ys) :
    Advances m src other s t := by
  constructor
  · intro s' sourceStep
    have sourceRun : Spec.initNext m s names entry xs = .ok s' := by
      cases run : Spec.initNext m s names entry xs with
      | error fault =>
          cases fault <;> simp [Spec.step, Spec.advance, left, run] at sourceStep
      | ok next =>
          have same : next = s' := by
            simpa [Spec.step, Spec.advance, left, run] using sourceStep
          subst s'
          rfl
    obtain ⟨t', targetRun, related⟩ := init_more st args sourceRun
    refine ⟨t', ?_, ?_⟩
    · simp [Spec.step, Spec.advance, right, targetRun]
    · exact ⟨ρ, related⟩
  · intro guard _ sourceWrong
    cases guard <;> cases left

/-- An operation whose only fault is an undefined step. -/
def OnlyInvalid {α : Type} (x : Exec α) : Prop := ∀ e, x = .error e → e = .invalid

namespace OnlyInvalid
variable {α β : Type}
theorem ok (x : α) : OnlyInvalid (.ok x) := fun _ h => by cases h
theorem pure (x : α) : OnlyInvalid (Pure.pure x : Exec α) := ok x
theorem invalid : OnlyInvalid (.error .invalid : Exec α) := fun _ h => by cases h; rfl
theorem throw : OnlyInvalid (MonadExcept.throw Fault.invalid : Exec α) := invalid
theorem bind {x : Exec α} {f : α → Exec β} (hx : OnlyInvalid x) (hf : ∀ y, OnlyInvalid (f y)) :
    OnlyInvalid (x >>= f) := by
  cases x with
  | ok y => exact hf y
  | error e => intro e' h; cases h; exact hx e rfl
theorem ite {c : Prop} [Decidable c] {x y : Exec α} (hx : OnlyInvalid x) (hy : OnlyInvalid y) :
    OnlyInvalid (if c then x else y) := by split <;> assumption
theorem ensure (g : Guard) (b : Bool) : OnlyInvalid (Spec.ensure g b) := by
  unfold Spec.ensure; exact ite (ok _) invalid
theorem need (x : Option α) : OnlyInvalid (Spec.need x) := by
  cases x <;> first | exact ok _ | exact invalid
theorem foldlM {f : β → α → Exec β} (hf : ∀ b x, OnlyInvalid (f b x)) (xs : List α) :
    ∀ b, OnlyInvalid (xs.foldlM f b) := by
  induction xs with
  | nil => exact fun b => ok b
  | cons x xs ih => intro b; rw [List.foldlM_cons]; exact bind (hf b x) ih
theorem foldlMA {f : β → α → Exec β} (hf : ∀ b x, OnlyInvalid (f b x)) (xs : Array α) (b : β) :
    OnlyInvalid (xs.foldlM f b) := by
  rw [← Array.foldlM_toList]; exact foldlM hf _ b
theorem forIn {f : α → β → Exec (ForInStep β)} (hf : ∀ x b, OnlyInvalid (f x b)) (xs : List α) :
    ∀ b, OnlyInvalid (ForIn.forIn xs b f) := by
  induction xs with
  | nil => exact fun b => ok b
  | cons x xs ih =>
    intro b; rw [List.forIn_cons]
    refine bind (hf x b) fun r => ?_
    cases r <;> first | exact ok _ | exact ih _
theorem live (h : Heap .bits32) (l : Location) : OnlyInvalid (Spec.live h l) :=
  bind (need _) fun _ => bind (ensure _ _) fun _ => pure _
theorem retains (h : Heap .bits32) (v : Val) (n : Nat) (c : Bool) :
    OnlyInvalid (Spec.retains h v n c) := by
  unfold Spec.retains
  refine bind (ensure _ _) fun _ => ?_
  split
  · exact throw
  · exact bind (ensure _ _) fun _ => pure _
  · exact bind (ensure _ _) fun _ => pure _
  · exact bind (live _ _) fun _ => pure _
theorem releaseAt : ∀ (n : Nat) (h : Heap .bits32) (v : Val), OnlyInvalid (Spec.releaseAt n h v)
  | n, h, .scalar _ => by unfold Spec.releaseAt; exact invalid
  | n, h, .erased => by unfold Spec.releaseAt; exact ok _
  | n, h, .object (.tagged ..) => by unfold Spec.releaseAt; exact ok _
  | 0, h, .object (.heap _) => by unfold Spec.releaseAt; exact invalid
  | n+1, h, .object (.heap l) => by
    unfold Spec.releaseAt
    refine bind (live _ _) fun c => ite (pure _) ?_
    refine bind (ensure _ _) fun _ => ite (pure _) ?_
    exact foldlMA (fun b x => releaseAt n b x) _ _
theorem release (h : Heap .bits32) (v : Val) : OnlyInvalid (Spec.release h v) := by
  simp only [Spec.release]
  exact releaseAt _ _ _
theorem checkedValue (v : Val) (t : ImpureType) : OnlyInvalid (Spec.checkedValue v t) := by
  unfold Spec.checkedValue
  exact ite (bind (ensure _ _) fun _ => pure _) (bind (ensure _ _) fun _ => pure _)
theorem bindParams (base : Env .bits32) (ps : Array Param) (vs : Array Val) :
    OnlyInvalid (Spec.bindParams base ps vs) := by
  unfold Spec.bindParams
  refine bind (ensure _ _) fun _ => ?_
  dsimp only
  rw [← Array.forIn_toList]
  refine bind (forIn (fun p r => ?_) _ _) fun _ => pure _
  split
  · exact pure _
  · exact bind (need _) fun _ => bind (checkedValue _ _) fun _ => pure _
end OnlyInvalid

/-- A closure application faults only as an undefined step. -/
theorem apply_onlyInvalid (s : St) (v : Val) (xs : Array Val) :
    OnlyInvalid (Spec.applyClosure m s v xs) := by
  unfold Spec.applyClosure
  refine .bind (.need _) fun l => .bind (.live _ _) fun c => ?_
  split
  · refine .bind (.need _) fun d => .bind (.ensure _ _) fun _ => .bind (.bindParams _ _ _) fun _ => ?_
    dsimp only
    split
    · refine .bind (.pure _) fun _ => ?_
      split <;> exact .pure _
    · refine .bind (.foldlMA (fun _ _ => .retains _ _ _ _) _ _) fun _ => .bind (.release _ _) fun _ => ?_
      split <;> exact .pure _
  · exact .throw
/-- The shape of a closure application transports backwards through the heap
and value relations. -/
theorem applyShape_back {ρ : Renaming} {s t : St} {v w : Val} {xs ys : Array Val}
    (states : States ρ s t) (values : V ρ v w) (args : Vs ρ xs ys)
    (target : ApplyShape m t.rt.heap w ys) : ApplyShape m s.rt.heap v xs := by
  rcases target with ⟨j, targetCell, f, arity, targetFixed, d, targetEnv,
    rfl, targetAt, targetLive, targetObject, found, targetBound⟩
  cases values with
  | heap pair =>
    obtain ⟨sourceCell, relatedTargetCell, sourceAt, relatedTargetAt, cells⟩ :=
      states.rt.heap.atPair pair
    have sameCell : relatedTargetCell = targetCell :=
      Option.some.inj (relatedTargetAt.symm.trans targetAt)
    subst relatedTargetCell
    cases sourceCell with
    | mk sourceObject sourceRc sourcePersistent sourceFrozen sourceLiveField =>
      have sourceLive : sourceLiveField = true := by
        have liveEq : sourceLiveField = targetCell.live := by
          exact cells.live
        rw [liveEq, targetLive]
      cases sourceObject with
      | closure sourceF sourceArity sourceFixed =>
        have objectRel : ObjRel ρ (.closure sourceF sourceArity sourceFixed)
            (.closure f arity targetFixed) := by
          simpa [targetObject] using cells.obj sourceLive
        cases objectRel with
        | closure _ _ captures =>
          have arrays : Vs ρ (sourceFixed ++ xs) (targetFixed ++ ys) :=
            Vs.append captures args
          have sizes : (sourceFixed ++ xs).size = (targetFixed ++ ys).size := arrays.1
          have boundBoth : Both (Envs ρ)
              (bindParams [] (d.params.extract 0 (sourceFixed ++ xs).size)
                ((sourceFixed ++ xs).extract 0 arity))
              (bindParams [] (d.params.extract 0 (targetFixed ++ ys).size)
                ((targetFixed ++ ys).extract 0 arity)) := by
            simpa only [sizes] using
              (bind_related (ρ := ρ) (base := .nil)
                (ps := d.params.extract 0 (sourceFixed ++ xs).size)
                (Vs.extract arrays 0 arity))
          have sourceBound : ∃ env, bindParams [] (d.params.extract 0 (sourceFixed ++ xs).size)
              ((sourceFixed ++ xs).extract 0 arity) = .ok env := by
            cases sourceRun : bindParams [] (d.params.extract 0 (sourceFixed ++ xs).size)
                ((sourceFixed ++ xs).extract 0 arity) with
            | error fault =>
                rw [sourceRun, targetBound] at boundBoth
                cases boundBoth
            | ok env => exact ⟨env, rfl⟩
          rcases sourceBound with ⟨sourceEnv, sourceBound⟩
          let sourceCell : Cell :=
            { object := .closure f arity sourceFixed
              rc := sourceRc, persistent := sourcePersistent, frozen := sourceFrozen
              live := sourceLiveField }
          exact ⟨_, sourceCell, f, arity, sourceFixed, d, sourceEnv,
            rfl, by simpa [sourceCell] using sourceAt,
            by simpa [sourceCell] using sourceLive, by simp [sourceCell], found, sourceBound⟩
      | ctor obj =>
          have impossible : ObjRel ρ (.ctor obj) (.closure f arity targetFixed) := by
            simpa [targetObject] using cells.obj sourceLive
          cases impossible
      | array fields =>
          have impossible : ObjRel ρ (.array fields) (.closure f arity targetFixed) := by
            simpa [targetObject] using cells.obj sourceLive
          cases impossible
      | boxed scalar =>
          have impossible : ObjRel ρ (.boxed scalar) (.closure f arity targetFixed) := by
            simpa [targetObject] using cells.obj sourceLive
          cases impossible
      | string value =>
          have impossible : ObjRel ρ (.string value) (.closure f arity targetFixed) := by
            simpa [targetObject] using cells.obj sourceLive
          cases impossible
      | natural value =>
          have impossible : ObjRel ρ (.natural value) (.closure f arity targetFixed) := by
            simpa [targetObject] using cells.obj sourceLive
          cases impossible
      | integer value =>
          have impossible : ObjRel ρ (.integer value) (.closure f arity targetFixed) := by
            simpa [targetObject] using cells.obj sourceLive
          cases impossible
      | byteArray value =>
          have impossible : ObjRel ρ (.byteArray value) (.closure f arity targetFixed) := by
            simpa [targetObject] using cells.obj sourceLive
          cases impossible
      | «opaque» value =>
          have impossible : ObjRel ρ (.opaque value) (.closure f arity targetFixed) := by
            simpa [targetObject] using cells.obj sourceLive
          cases impossible

/-- A successful closure-application transition transfers across related
function values and argument arrays. -/
theorem apply_step {v w : Val} {xs ys : Array Val}
    (st : States ρ s t) (values : V ρ v w) (args : Vs ρ xs ys)
    (left : s.control = .apply v xs)
    (right : t.control = .apply w ys) :
    Advances m src other s t := by
  constructor
  · intro s' sourceStep
    have sourceRun : Spec.applyClosure m s v xs = .ok s' := by
      cases run : Spec.applyClosure m s v xs with
      | error fault =>
          cases fault <;> simp [Spec.step, Spec.advance, left, run] at sourceStep
      | ok next =>
          have same : next = s' := by
            simpa [Spec.step, Spec.advance, left, run] using sourceStep
          subst s'
          rfl
    obtain ⟨t', targetRun, related⟩ := apply_more m st values args sourceRun
    refine ⟨t', ?_, related⟩
    · simp [Spec.step, Spec.advance, right, targetRun]
  · intro guard _ sourceWrong
    cases guard <;> cases left
    case refl _ noShape =>
      cases run : Spec.applyClosure m t w ys with
      | ok next =>
          exact absurd (applyShape_back st values args (applyClosure_shape run)) noShape
      | error fault =>
          cases apply_onlyInvalid t w ys fault run
          exact ⟨_, by simp only [Spec.step, Spec.advance, right, run]; rfl⟩

end FirTalos.Binary.ExternalEmbedding
