import FirTalos.Binary.ExternalNameCallSite
import FirTalos.Binary.CompiledAbi

/-! # Names of the resident Nat.mod, shiftRight and log2 helpers -/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Fir.Wasm Fir.Wasm.Emit

theorem natModAvailable : Grows (ResidentNatMod.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact Growth.refl _
    | refine Growth.push ?_ ⟨"fir_ext_Nat_mod", rfl⟩
      exact (Growth.refl _).map _ (by intro; rfl)

theorem natShiftAvailable : Grows (ResidentNatShift.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatShift.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | exact Growth.refl _
    | repeat' refine Growth.push ?_ ⟨_, rfl⟩
      refine Growth.map ?_ _ (by intro; rfl)
      exact callSiteRewrite_grows (CompiledAbi.mapError_ok
        (φ := ResidentNatShift.LinkError.callSite) (by assumption))

end FirTalos.Binary.ExternalNames
