import FirBlueprint.Targets.ResidentArithZeroImportPrograms
import FirBlueprint.Targets.NatAddResidentLinkedUnconditional

open Lean Fir.Wasm Fir.Wasm.Emit
open private toString_eval from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private rewriteInstructionsBatch rewriteInstructionBatch from Fir.Wasm.Emit.ResidentLinker

namespace FirBlueprint.Targets.ResidentArithZeroImport

attribute [local cbv_eval] toString_eval rewriteInstructionsBatch.eq_def rewriteInstructionBatch.eq_def

set_option maxRecDepth 8192
set_option pp.maxSteps 350
set_option maxHeartbeats 900000
set_option cbv.maxSteps 4000000

theorem factorial_validated (k : AbiKind) (object : k.isObjectLike = true) :
    validateModule (factorialLinked k) = .ok () := by
  cases k <;> cases object
  all_goals cbv

theorem triangular_validated (k : AbiKind) (object : k.isObjectLike = true) :
    validateModule (triangularLinked k) = .ok () := by
  cases k <;> cases object
  all_goals cbv

section
attribute [local cbv_opaque] validateModule

private theorem exists_of_isOk {e : Except ε α} (h : e.isOk = true) : ∃ a, e = .ok a := by
  cases e with
  | error => contradiction
  | ok a => exact ⟨a, rfl⟩

theorem factorial_adapted (k : AbiKind) (object : k.isObjectLike = true) :
    ∃ target, FirTalos.adapt (factorialLinked k) = .ok target := by
  cases k <;> cases object
  all_goals
    apply exists_of_isOk
    unfold FirTalos.adapt
    rw [factorial_validated _ rfl]
    cbv

theorem triangular_adapted (k : AbiKind) (object : k.isObjectLike = true) :
    ∃ target, FirTalos.adapt (triangularLinked k) = .ok target := by
  cases k <;> cases object
  all_goals
    apply exists_of_isOk
    unfold FirTalos.adapt
    rw [triangular_validated _ rfl]
    cbv

open private replacementPlan installPlan from FirBlueprint.Targets.ResidentArithZeroImportLink
open private RewritePlan RewritePlan.mk from Fir.Wasm.Emit.ResidentLinker
open FirBlueprint.Contracts.ArithFragment FirBlueprint.Targets.ArithFragment.Examples

private def litPlan (a b : Nat) : Std.HashMap CallTarget (List Instruction) :=
  (({} : Std.HashMap CallTarget (List Instruction)).insert
    (.runtime (.literal (.nat a) .tobject)) [.i32Const .tobject (word a)]).insert
    (.runtime (.literal (.nat b) .tobject)) [.i32Const .tobject (word b)]

local instance : ReflBEq CallTarget where
  rfl := by
    intro a
    cases a with
    | declaration name => exact beq_self_eq_true name
    | runtime op => exact beq_self_eq_true op

local instance : LawfulBEq CallTarget where
  eq_of_beq := by
    intro a b eq
    cases a <;> cases b
    · exact congrArg CallTarget.declaration (eq_of_beq eq)
    · contradiction
    · contradiction
    · exact congrArg CallTarget.runtime (eq_of_beq eq)

private theorem litPlan_getD_decl (a b : Nat) (n : Name) (fallback : List Instruction) :
    (litPlan a b).getD (.declaration n) fallback = fallback := by
  unfold litPlan
  rw [Std.HashMap.getD_insert, ite_eq_right (by intro h; cases h)]
  rw [Std.HashMap.getD_insert, ite_eq_right (by intro h; cases h)]
  exact Std.HashMap.getD_emptyWithCapacity

private theorem litPlan_getD_second (a b : Nat) (fallback : List Instruction) :
    (litPlan a b).getD (.runtime (.literal (.nat b) .tobject)) fallback =
      [.i32Const .tobject (word b)] := by
  unfold litPlan
  rw [Std.HashMap.getD_insert, ite_eq_left (beq_self_eq_true _)]

private theorem litPlan_getD_first (a b : Nat) (hne : b ≠ a) (fallback : List Instruction) :
    (litPlan a b).getD (.runtime (.literal (.nat a) .tobject)) fallback =
      [.i32Const .tobject (word a)] := by
  unfold litPlan
  rw [Std.HashMap.getD_insert, ite_eq_right]
  · rw [Std.HashMap.getD_insert, ite_eq_left (beq_self_eq_true _)]
  · intro h
    have := eq_of_beq h
    injection this with h1
    injection h1 with h2
    injection h2 with h3
    exact hne h3

attribute [local cbv_opaque] symbolicHelper

private theorem factorialPlan (k : AbiKind) : replacementPlan (factorialSymbolic k) =
    .ok (litPlan 0 1, #[symbolicHelper .eq, symbolicHelper .sub, symbolicHelper .mul]) := by cbv

private theorem factorialRewrite :
    rewriteInstructionsBatch (RewritePlan.mk (litPlan 0 1) #[])
      (recursiveFunction factorialEntry .eq .mul 0 1 .tobject false).body =
      (recursiveFunction factorialEntry .eq .mul 0 1 .tobject true).body := by
  simp only [recursiveFunction, rewriteInstructionsBatch.eq_def, rewriteInstructionBatch.eq_def,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    Bool.false_eq_true, ↓reduceIte,
    litPlan_getD_decl, litPlan_getD_second, litPlan_getD_first 0 1 (by decide)]

private theorem factorialInstall (k : AbiKind) : installPlan (factorialSymbolic k) (litPlan 0 1)
    #[symbolicHelper .eq, symbolicHelper .sub, symbolicHelper .mul] = factorialLinked k := by
  unfold installPlan factorialSymbolic FirBlueprint.Targets.ArithFragment.arithSymbolicModule
  simp only [Array.map_singleton]
  have rewrite : rewriteInstructionsBatch (RewritePlan.mk (litPlan 0 1) #[])
      (recursiveFunction factorialEntry .eq .mul 0 1 k false).body =
      (recursiveFunction factorialEntry .eq .mul 0 1 k true).body := factorialRewrite
  rw [rewrite]
  rfl

theorem factorial_linked (k : AbiKind) (object : k.isObjectLike = true) :
    linkImmediate (factorialSymbolic k) = .ok (factorialLinked k) := by
  simp only [linkImmediate, factorialPlan, Bind.bind, Except.bind, factorialInstall,
    factorial_validated k object, Except.mapError, pure, Except.pure]

private theorem triangularPlan (k : AbiKind) : replacementPlan (triangularSymbolic k) =
    .ok (litPlan 1 0, #[symbolicHelper .lt, symbolicHelper .sub, symbolicHelper .add]) := by cbv

private theorem triangularRewrite :
    rewriteInstructionsBatch (RewritePlan.mk (litPlan 1 0) #[])
      (recursiveFunction triangularSumEntry .lt .add 1 0 .tobject false).body =
      (recursiveFunction triangularSumEntry .lt .add 1 0 .tobject true).body := by
  simp only [recursiveFunction, rewriteInstructionsBatch.eq_def, rewriteInstructionBatch.eq_def,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    Bool.false_eq_true, ↓reduceIte,
    litPlan_getD_decl, litPlan_getD_second, litPlan_getD_first 1 0 (by decide)]

private theorem triangularInstall (k : AbiKind) : installPlan (triangularSymbolic k) (litPlan 1 0)
    #[symbolicHelper .lt, symbolicHelper .sub, symbolicHelper .add] = triangularLinked k := by
  unfold installPlan triangularSymbolic FirBlueprint.Targets.ArithFragment.arithSymbolicModule
  simp only [Array.map_singleton]
  have rewrite : rewriteInstructionsBatch (RewritePlan.mk (litPlan 1 0) #[])
      (recursiveFunction triangularSumEntry .lt .add 1 0 k false).body =
      (recursiveFunction triangularSumEntry .lt .add 1 0 k true).body := triangularRewrite
  rw [rewrite]
  rfl

theorem triangular_linked (k : AbiKind) (object : k.isObjectLike = true) :
    linkImmediate (triangularSymbolic k) = .ok (triangularLinked k) := by
  simp only [linkImmediate, triangularPlan, Bind.bind, Except.bind, triangularInstall,
    triangular_validated k object, Except.mapError, pure, Except.pure]

end

end FirBlueprint.Targets.ResidentArithZeroImport
