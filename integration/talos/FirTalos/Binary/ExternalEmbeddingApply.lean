module

public import FirTalos.Binary.ExternalEmbeddingStep
public import FirTalos.Binary.ExternalEmbeddingRetain
public import FirTalos.Binary.ExternalEmbeddingEnv
public import FirTalos.Binary.ExternalEmbeddingRelease
public import FirTalos.Binary.ExternalEmbeddingAlloc
public import FirTalos.Binary.ExternalEmbeddingMono

/-!
# Closure application under a heap embedding
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

theorem Vs.append {ρ : Renaming} {xs ys as bs : Array Val}
    (left : Vs ρ xs ys) (right : Vs ρ as bs) : Vs ρ (xs ++ as) (ys ++ bs) := by
  rcases left with ⟨leftSize, leftAt⟩
  rcases right with ⟨rightSize, rightAt⟩
  refine ⟨by simp [leftSize, rightSize], ?_⟩
  intro i hLeft hRight
  rw [Array.size_append] at hLeft hRight
  by_cases before : i < xs.size
  · have beforeRight : i < ys.size := by omega
    simpa only [Array.getElem_append_left before,
      Array.getElem_append_left beforeRight] using leftAt i before beforeRight
  · have afterLeft : xs.size ≤ i := Nat.le_of_not_gt before
    have afterRight : ys.size ≤ i := by omega
    have indexLeft : i - xs.size < as.size := by omega
    have indexRight : i - ys.size < bs.size := by omega
    have indexEq : i - xs.size = i - ys.size := by omega
    have indexRight' : i - xs.size < bs.size := by omega
    rw [Array.getElem_append_right afterLeft, Array.getElem_append_right afterRight]
    simpa [indexEq] using rightAt (i - xs.size) indexLeft indexRight'

theorem Vs.extract {ρ : Renaming} {xs ys : Array Val}
    (values : Vs ρ xs ys) (start stop : Nat) :
    Vs ρ (xs.extract start stop) (ys.extract start stop) := by
  refine ⟨by simp [values.1], ?_⟩
  intro i left right
  have leftSize : i < min stop xs.size - start := by simpa using left
  have rightSize : i < min stop ys.size - start := by simpa [values.1] using right
  have leftAt : start + i < xs.size := by omega
  have rightAt : start + i < ys.size := by omega
  simpa only [Array.getElem_extract, Nat.zero_add] using values.2 (start + i) leftAt rightAt

private theorem valuesPairs {ρ : Renaming} {xs ys : Array Val}
    (values : Vs ρ xs ys) : Pairs (V ρ) xs.toList ys.toList := by
  obtain ⟨size, each⟩ := values
  obtain ⟨xs⟩ := xs
  obtain ⟨ys⟩ := ys
  simp only [List.size_toArray, List.getElem_toArray] at size each
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons y ys => simp at size
  | cons x xs ih =>
      cases ys with
      | nil => simp at size
      | cons y ys =>
          exact .cons (each 0 (by simp) (by simp))
            (ih ys (by simpa using size) fun i left right =>
              by simpa using each (i + 1) (by simpa using left) (by simpa using right))

private theorem Pairs.retainFold {ρ : Renaming} {xs ys : List Val}
    {h k : H} (paired : Pairs (V ρ) xs ys) (heaps : Heaps ρ h k) :
    Both (Heaps ρ) (xs.foldlM (fun heap value => Spec.retains heap value) h)
      (ys.foldlM (fun heap value => Spec.retains heap value) k) := by
  induction paired generalizing h k with
  | nil => exact .ok heaps
  | @cons x y xs ys head tail ih =>
      simp only [List.foldlM_cons]
      exact (retains_both heaps head 1 true).bind fun h' k' related => ih related

theorem arrayRetainFold {ρ : Renaming} {xs ys : Array Val} {h k : H}
    (values : Vs ρ xs ys) (heaps : Heaps ρ h k) :
    Both (Heaps ρ) (xs.foldlM (fun heap value => Spec.retains heap value) h)
      (ys.foldlM (fun heap value => Spec.retains heap value) k) := by
  have paired := valuesPairs values
  simpa only [← List.foldlM_toArray] using Pairs.retainFold paired heaps

def applyOwnership (heap : H) (loc : Location) (cell : Cell) (fixed : Array Val) : Exec H :=
  if cell.exclusive then
    pure (heap.setIfInBounds loc { cell with live := false, rc := 0 })
  else do
    let heap ← fixed.foldlM (fun heap value => Spec.retains heap value) heap
    Spec.release heap (.object (.heap loc))

private theorem CellRel.dead {ρ : Renaming} {c d : Cell} (related : CellRel ρ c d) :
    CellRel ρ { c with live := false, rc := 0 } { d with live := false, rc := 0 } := by
  refine ⟨by simp, by simp, related.persistent, related.frozen, related.charge, ?_⟩
  intro dead
  cases dead

theorem applyOwnership_more {ρ : Renaming} {h k h' : H} {i j : Location}
    {c d : Cell} {fixed otherFixed : Array Val}
    (heaps : Heaps ρ h k) (pair : ρ.pairs i j) (cells : CellRel ρ c d)
    (captures : Vs ρ fixed otherFixed)
    (run : applyOwnership h i c fixed = .ok h') :
    ∃ k', applyOwnership k j d otherFixed = .ok k' ∧ Heaps ρ h' k' := by
  by_cases exclusive : c.exclusive = true
  · have targetExclusive : d.exclusive = true := by
      rw [← cells.exclusive, exclusive]
    have run' : (Except.ok (h.setIfInBounds i { c with live := false, rc := 0 }) : Exec H) =
        .ok h' := by
      simpa [applyOwnership, exclusive, Pure.pure, Except.pure] using run
    have hEq : h' = h.setIfInBounds i { c with live := false, rc := 0 } :=
      (Except.ok.inj run').symm
    subst h'
    refine ⟨k.setIfInBounds j { d with live := false, rc := 0 }, ?_,
      heaps.set pair (CellRel.dead cells)⟩
    simp [applyOwnership, targetExclusive, Pure.pure, Except.pure]
  · have sourceShared : c.exclusive = false := by
      cases value : c.exclusive <;> simp_all
    have targetShared : d.exclusive = false := by
      rw [← cells.exclusive, sourceShared]
    have ownerRun :
        (do
          let retained ← fixed.foldlM (fun heap value => Spec.retains heap value) h
          Spec.release retained (.object (.heap i))) = .ok h' := by
      simpa [applyOwnership, sourceShared] using run
    obtain ⟨retained, retainRun, releaseRun⟩ := Spec.bind_ok ownerRun
    have retainsBoth := arrayRetainFold captures heaps
    obtain ⟨targetRetained, targetRetainRun, retainedRelated⟩ :=
      retainsBoth.left_ok retainRun
    obtain ⟨targetHeap, targetReleaseRun, finalRelated⟩ :=
      release_more retainedRelated (.heap pair) true none releaseRun
    refine ⟨targetHeap, ?_, finalRelated⟩
    unfold applyOwnership
    rw [targetShared]
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
      targetRetainRun, targetReleaseRun]

def applyFinish (base : St) (f : Name) (arity : Nat)
    (all : Array Val) (heap : H) : St :=
  if all.size < arity then
    let (heap', value) := Spec.alloc heap (.closure f arity all)
    { base with control := .ret value, rt.heap := heap' }
  else
    let frames := if arity < all.size then
      .apply (all.extract arity all.size) :: base.frames else base.frames
    { base with control := .call f (all.extract 0 arity), frames, rt.heap := heap }

theorem applyFinish_more {ρ : Renaming} {s t : St} {f : Name}
    {left right : Array Val} {h k : H} (states : States ρ s t)
    (heaps : Heaps ρ h k) (all : Vs ρ left right) (arity : Nat) :
    ∃ σ, Extends ρ σ ∧
      States σ (applyFinish s f arity left h) (applyFinish t f arity right k) := by
  by_cases short : left.size < arity
  · have targetShort : right.size < arity := by rw [← all.1]; exact short
    obtain ⟨σ, ext, newHeaps, result⟩ :=
      heaps.alloc (@ObjRel.closure ρ left right f arity all)
    refine ⟨σ, ext, ?_⟩
    simp [applyFinish, short, targetShort]
    exact ⟨.ret .owned result, Frames.pairs_mono states.frames ext,
      ⟨newHeaps, Globals.mono states.rt.globals ext, states.rt.world, states.rt.trace⟩⟩
  · have targetShort : ¬ right.size < arity := by rw [← all.1]; exact short
    have extracted := Vs.extract all 0 arity
    by_cases extra : arity < left.size
    · have targetExtra : arity < right.size := by rw [← all.1]; exact extra
      have suffix : Vs ρ (left.extract arity left.size) (right.extract arity right.size) := by
        simpa [all.1] using Vs.extract all arity left.size
      refine ⟨ρ, Extends.refl ρ, ?_⟩
      simp [applyFinish, short, targetShort, extra, targetExtra]
      exact ⟨.call f extracted, .cons (.apply suffix) states.frames,
        ⟨heaps, states.rt.globals, states.rt.world, states.rt.trace⟩⟩
    · have targetExtra : ¬ arity < right.size := by rw [← all.1]; exact extra
      refine ⟨ρ, Extends.refl ρ, ?_⟩
      simp [applyFinish, short, targetShort, extra, targetExtra]
      exact ⟨.call f extracted, states.frames,
        ⟨heaps, states.rt.globals, states.rt.world, states.rt.trace⟩⟩

end FirTalos.Binary.ExternalEmbedding
