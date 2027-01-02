import FirTalos.Binary.JointReleased

/-! # The released-block host for natural division and remainder -/

set_option autoImplicit false

namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives

def NatDiv.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.div ∧ TwoObjects m n

def NatMod.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.mod ∧ TwoObjects m n

theorem NatDiv.served : Served tablePrimitives tableHostIn NatDiv.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.div) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

theorem NatMod.served : Served tablePrimitives tableHostIn NatMod.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.mod) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

end FirTalos.Linking.Joint
