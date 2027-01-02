module

public import FirTalos.Binary.HelperStays

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Fir.Wasm
open FirTalos.Linker (regl reglOne)

/-- Adapt a call-only rewrite after global indices have been remapped. -/
private def reglRewrite (φ : Instruction → Instruction) (ρ : Nat → Nat) :
    Instruction → Instruction
  | .call t => reglOne ρ (φ (.call t))
  | .block l body => .block l (body.map (reglRewrite φ ρ))
  | .loop l body => .loop l (body.map (reglRewrite φ ρ))
  | .ifElse yes no => .ifElse (yes.map (reglRewrite φ ρ)) (no.map (reglRewrite φ ρ))
  | i => i

private theorem reglRewrite_isRewriter {φ : Instruction → Instruction}
    (ρ : Nat → Nat) : Rewriter (reglRewrite φ ρ) := by
  constructor
  · intro l body
    simp [reglRewrite]
  · intro l body
    simp [reglRewrite]
  · intro yes no
    simp [reglRewrite]
  · intro i hCall hBlock hLoop hIf
    cases i <;> simp_all [reglRewrite]

mutual
  private theorem regl_map_rewriter {φ : Instruction → Instruction}
      (h : Rewriter φ) (ρ : Nat → Nat) :
      ∀ body : List Instruction,
        regl ρ (body.map φ) = (regl ρ body).map (reglRewrite φ ρ)
    | [] => by simp [regl]
    | i :: is => by
        simp only [List.map_cons, regl]
        rw [reglOne_rewriter h ρ i, regl_map_rewriter h ρ is]
  termination_by body => sizeOf body

  private theorem reglOne_rewriter {φ : Instruction → Instruction}
      (h : Rewriter φ) (ρ : Nat → Nat) (i : Instruction) :
      reglOne ρ (φ i) = reglRewrite φ ρ (reglOne ρ i) := by
    cases i
    case block l body =>
      simp only [h.block, reglOne, reglRewrite, regl_map_rewriter h ρ body]
    case loop l body =>
      simp only [h.loop, reglOne, reglRewrite, regl_map_rewriter h ρ body]
    case ifElse yes no =>
      simp only [h.ifElse, reglOne, reglRewrite,
        regl_map_rewriter h ρ yes, regl_map_rewriter h ρ no]
    case call target => simp [reglOne, reglRewrite]
    all_goals rw [h.other] <;> simp [reglOne, reglRewrite]
  termination_by sizeOf i
end

/-- A call-only rewrite commutes with the linker's global remapping after
adapting its call results to the remapped instructions. -/
theorem Rewriter.regl {φ : Instruction → Instruction} (h : Rewriter φ)
    (ρ : Nat → Nat) :
    ∃ ψ, Rewriter ψ ∧ ∀ body, regl ρ (body.map φ) = (regl ρ body).map ψ := by
  exact ⟨reglRewrite φ ρ, reglRewrite_isRewriter ρ, regl_map_rewriter h ρ⟩

end FirTalos.Binary.HelperStays
