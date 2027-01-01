module

public import FirTalos.Binary.Supplied.Typing
import all Fir.Wasm.Validate

/-! The stack effect of each emitted atomic instruction. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.HostedRuntimeLaws

open private validateFunctionWithIndex from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

/-! ## 3. `AtomicStackEffect` for all emitted FIR instructions -/

theorem neverFall_unreachable : NeverFallthrough .unreachable := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h => ?_⟩
  cases fuel <;> simp [Wasm.execOne.eq_def] at h

theorem atomic_push1_const (v : UInt32) : AtomicStackEffect (.const v) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

theorem atomic_push1_constI64 (v : UInt64) : AtomicStackEffect (.constI64 v) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

theorem atomic_push1_f32Const (v : UInt32) : AtomicStackEffect (.f32Const v) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

theorem atomic_push1_f64Const (v : UInt64) : AtomicStackEffect (.f64Const v) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

theorem atomic_push1_localGet (idx : Nat) : AtomicStackEffect (.localGet idx) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; dsimp only at h
      split at h <;> cases h; simp

theorem atomic_push1_globalGet (idx : Nat) : AtomicStackEffect (.globalGet idx) 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; dsimp only at h
      split at h <;> cases h; simp

theorem atomic_push1_memorySize : AtomicStackEffect .memorySize 0 1 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f => rw [Wasm.execOne.eq_def] at h; cases h; simp

theorem atomic_pop1_localSet (idx : Nat) : AtomicStackEffect (.localSet idx) 1 0 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v vs =>
          rw [hv] at h; dsimp only at h
          split at h <;> cases h; simp

theorem atomic_pop1_globalSet (idx : Nat) : AtomicStackEffect (.globalSet idx) 1 0 := by
  refine ⟨trivial, fun {α fuel m env st st' l l'} h _ => ?_⟩
  cases fuel with
  | zero => rw [Wasm.execOne.eq_def] at h; cases h
  | succ f =>
      rw [Wasm.execOne.eq_def] at h; dsimp only at h
      cases hv : l.values with
      | nil => rw [hv] at h; cases h
      | cons v vs =>
          rw [hv] at h; dsimp only at h
          split at h <;> cases h; simp

end FirTalos.Linking
