import FirTalos.Binary.ExternalEmbeddingInit
import FirTalos.Binary.ExternalEmbeddingApplyEnd

/-! # Initialization and closure-application source transitions -/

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

end FirTalos.Binary.ExternalEmbedding
