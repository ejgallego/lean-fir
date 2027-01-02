import FirTalos.Binary.NatDivDirect
import FirTalos.Binary.NatDivModOp
import FirTalos.Binary.NatDivReserve
import FirTalos.Binary.NatDivSingleCode

/-! # Linked natural division and remainder

The single-limb and short-quotient arms finish the worker obligations.
The multi-limb arm uses the reversible dividend scan. All three share
the same allocation and exhaustion continuation. -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivGeneric

theorem narrow (q : Bool) : Narrow q where
  single := by
    intro sm n g start host st t a b x y H sv base mem left right body P pos le small ad post
    rw [NatDivSingle.adapted H] at ad
    cases ad
    exact NatDivSingle.body_wp H sv base mem left right pos le small post
  short := NatDivShort.short_branch

end FirTalos.Binary.NatDivGeneric

namespace FirTalos.Linking.Joint

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit FirTalos.Binary.NatDivGeneric FirTalos.Linking.NatMulDiv
open private modCallSiteRewrite binaryImmediateTest binaryPrefix binaryFallback boxImmediatePayload
  from Fir.Wasm.Emit.ResidentNatArithmetic

/-- Linked helper for `Nat.div` on the released-block host. -/
noncomputable def NatDiv.entry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ NatDiv.Typed mod n
  owns t := t = .declaration ``Nat.div
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make := code true
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; rintro ⟨_, h⟩; cases h
  ordinary := by
    rintro _ _ d attr ⟨_, eq, rfl, d', attr', found', ext', hNotPanic, _⟩ found ext
    cases eq; cases Option.some.inj (found.symm.trans found')
    cases (by injection ext.symm.trans ext' : attr = attr'); exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨_, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact natMulDivHelpers_free _ (public_mem true)
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [snippet, Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact NatDiv.served.total w p t
    related := by
      rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩
      cases eq
      exact NatDiv.served.related p t }
  installed := placed true
  operates := div_operates (narrow true)

/-- Linked helper for `Nat.mod` on the released-block host. -/
noncomputable def NatMod.entry : HelperEntry tablePrimitives tableHostIn where
  covers mod t := ∃ n, t = .declaration n ∧ NatMod.Typed mod n
  owns t := t = .declaration ``Nat.mod
  owned := by rintro _ _ ⟨_, rfl, rfl, _⟩; rfl
  make := code false
  scratch := FirTalos.Binary.NatDivGeneric.scratch
  reserved := FirTalos.Binary.NatDivGeneric.reserved
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; rintro ⟨_, h⟩; cases h
  ordinary := by
    rintro _ _ d attr ⟨_, eq, rfl, d', attr', found', ext', hNotPanic, _⟩ found ext
    cases eq; cases Option.some.inj (found.symm.trans found')
    cases (by injection ext.symm.trans ext' : attr = attr'); exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨_, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact natMulDivHelpers_free _ (public_mem false)
  falls := by
    rintro _ _ _ _ ⟨rfl, _⟩
    simp [snippet, Linker.Falls, Linker.flows, Linker.flowsOne, modCallSiteRewrite,
      binaryPrefix, binaryImmediateTest, binaryFallback, boxImmediatePayload,
      ResidentBigNumeric.immediateNaturalPayload]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact NatMod.served.total w p t
    related := by
      rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩
      cases eq
      exact NatMod.served.related p t }
  installed := placed false
  operates := mod_operates (narrow false)

end FirTalos.Linking.Joint
