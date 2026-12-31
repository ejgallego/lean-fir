module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentLinker

/-!
# The linker replaces calls

`subst c` replaces every call by the instructions that `c` gives for its target. The
steps of the resident linker are substitutions on the functions of the program.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linker
open Lean Fir.Wasm Fir.Wasm.Emit

abbrev Code := CallTarget → List Instruction

mutual
def subst (c : Code) : List Instruction → List Instruction
  | [] => []
  | i :: is => substOne c i ++ subst c is
termination_by is => sizeOf is
def substOne (c : Code) : Instruction → List Instruction
  | .call t => c t
  | .block l b => [.block l (subst c b)]
  | .loop l b => [.loop l (subst c b)]
  | .ifElse a b => [.ifElse (subst c a) (subst c b)]
  | i => [i]
termination_by i => sizeOf i
end

/-- Do one substitution and then another. -/
def andThen (c d : Code) : Code := fun t => subst d (c t)

theorem subst_append (c : Code) (p q : List Instruction) : subst c (p ++ q) = subst c p ++ subst c q := by
  induction p with
  | nil => simp [subst]
  | cons i p ih => simp [subst, ih]

theorem subst_flatMap (c : Code) (p : List Instruction) : subst c p = p.flatMap (substOne c) := by
  induction p with
  | nil => simp [subst]
  | cons i p ih => simp [subst, ih]

theorem subst_single (c : Code) (i : Instruction) : subst c [i] = substOne c i := by simp [subst]

mutual
theorem subst_subst (c d : Code) : ∀ p, subst d (subst c p) = subst (andThen c d) p
  | [] => by simp [subst]
  | i :: is => by rw [subst, subst_append, substOne_subst c d i, subst_subst c d is, subst]
termination_by p => sizeOf p
theorem substOne_subst (c d : Code) : ∀ i, subst d (substOne c i) = substOne (andThen c d) i
  | .call t => by simp only [substOne, andThen]
  | .block l b => by simp only [substOne, subst_single]; rw [subst_subst c d b]
  | .loop l b => by simp only [substOne, subst_single]; rw [subst_subst c d b]
  | .ifElse a b => by simp only [substOne, subst_single]; rw [subst_subst c d a, subst_subst c d b]
  | i => by
    cases i <;> first
      | (simp only [substOne, subst_single]; done)
      | (simp only [substOne, andThen]; done)
      | (rename_i a b; simp only [substOne, subst_single]; rw [subst_subst c d a, subst_subst c d b]; done)
      | (rename_i l b; simp only [substOne, subst_single]; rw [subst_subst c d b])
termination_by i => sizeOf i
end

def keep : Code := fun t => [.call t]

mutual
theorem subst_keep : ∀ p, subst keep p = p
  | [] => by simp [subst]
  | i :: is => by rw [subst, substOne_keep i, subst_keep is]; rfl
termination_by p => sizeOf p
theorem substOne_keep : ∀ i, substOne keep i = [i]
  | .block l b => by simp only [substOne]; rw [subst_keep b]
  | .loop l b => by simp only [substOne]; rw [subst_keep b]
  | .ifElse a b => by simp only [substOne]; rw [subst_keep a, subst_keep b]
  | i => by
    cases i <;> first
      | (simp only [substOne, keep]; done)
      | (rename_i a b; simp only [substOne]; rw [subst_keep a, subst_keep b]; done)
      | (rename_i l b; simp only [substOne]; rw [subst_keep b])
termination_by i => sizeOf i
end

/-! ## The rewriters of the linker -/

open Fir.Wasm.Emit.ResidentLinker (rewriteInstructionsBatch rewriteInstructionBatch RewritePlan)

/-- What the plan puts in place of a call. -/
def planCode (plan : RewritePlan) : Code := fun t => rewriteInstructionBatch plan (.call t)

mutual
theorem batch_subst (plan : RewritePlan) : ∀ p, rewriteInstructionsBatch plan p = subst (planCode plan) p
  | [] => by simp [rewriteInstructionsBatch, subst]
  | i :: is => by
    have h := batch_subst plan is
    rw [rewriteInstructionsBatch] at h ⊢
    rw [List.flatMap_cons, h, batchOne_subst plan i, subst]
termination_by p => sizeOf p
theorem batchOne_subst (plan : RewritePlan) : ∀ i, rewriteInstructionBatch plan i = substOne (planCode plan) i
  | .call t => by simp only [substOne, planCode]
  | .block l b => by rw [rewriteInstructionBatch, substOne, batch_subst plan b]
  | .loop l b => by rw [rewriteInstructionBatch, substOne, batch_subst plan b]
  | .ifElse a b => by rw [rewriteInstructionBatch, substOne, batch_subst plan a, batch_subst plan b]
  | i => by
    cases i <;> first
      | (simp only [substOne, planCode]; done)
      | (simp only [rewriteInstructionBatch, substOne]; done)
      | (rename_i a b; simp only [rewriteInstructionBatch, substOne]; rw [batch_subst plan a, batch_subst plan b]; done)
      | (rename_i l b; simp only [rewriteInstructionBatch, substOne]; rw [batch_subst plan b])
termination_by i => sizeOf i
end

end FirTalos.Linker
