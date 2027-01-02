module

public import FirTalos.Binary.Outside.ProbeFlow
public import FirTalos.Binary.LinkerNatArith
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentBigNumeric
import all Fir.Wasm.Emit.ResidentNatArithmetic
import all Fir.Wasm.Emit.ResidentNatShift
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentUSize
import all FirTalos.Binary.LinkerNatArith

/-!
# Inline calls in the closed resident linker

Check control flow and helper calls of the actual rewrite bodies. The
large-number step sees the internal names installed by the preceding
numeric step. A registry member has a stable body even if the operation
has no entry in the semantic table.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays FirTalos.Binary.LinkerNatArith
open private residentNumeric_extName_eq isHelper_of_simple from FirTalos.Binary.LinkerNatArith
open FirTalos.Linker (targets targetsOne)

set_option maxHeartbeats 850000
set_option maxRecDepth 4096

section
open private natDecisionCallSiteRewriteFor natAddCallSiteBody natSubCallSiteBody
  boxImmediatePayload
  from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (natAddCallSiteRewriteFor natSubCallSiteRewriteFor)
open Fir.Wasm.Emit.ResidentBigNumeric (internalCallSiteRewrites natDecisionCallSiteBody)

theorem valid_big :
    internalCallSiteRewrites.toList.all (fun r => valid r.body) = true := by
  simp [internalCallSiteRewrites, natAddCallSiteRewriteFor, natSubCallSiteRewriteFor,
    natDecisionCallSiteRewriteFor, natAddCallSiteBody, natSubCallSiteBody, natDecisionCallSiteBody,
    boxImmediatePayload, ResidentBigNumeric.immediateNaturalPayload, valid, Linker.flows,
    Linker.flowsOne, targets, targetsOne, stable]
  decide_names

end

section
open private landCallSiteRewrite modCallSiteRewrite mulCallSiteRewrite binaryImmediateTest binaryPrefix
  binaryFallback retypeTaggedWord boxImmediatePayload from Fir.Wasm.Emit.ResidentNatArithmetic

theorem valid_arith :
    ResidentNatArithmetic.callSiteRewrites.toList.all (fun r => valid r.body) = true := by
  simp [ResidentNatArithmetic.callSiteRewrites, landCallSiteRewrite, modCallSiteRewrite,
    mulCallSiteRewrite, binaryImmediateTest, binaryPrefix, binaryFallback, retypeTaggedWord,
    boxImmediatePayload, ResidentBigNumeric.immediateNaturalPayload, valid, Linker.flows,
    Linker.flowsOne, targets, targetsOne, stable]
  change isHelper (ResidentNumeric.externalName `Nat.land) = true ∧
    isHelper (ResidentNumeric.externalName `Nat.mod) = true ∧
    isHelper (ResidentNumeric.externalName `Nat.mul) = true
  rw [residentNumeric_extName_eq "Nat" "land" "Nat_land"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    residentNumeric_extName_eq "Nat" "mod" "Nat_mod"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    residentNumeric_extName_eq "Nat" "mul" "Nat_mul"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  repeat' constructor
  all_goals exact isHelper_of_simple _ (by decide) (by decide_names)

end

section
open private decodeTrustedNaturalIndex elementAddressFor from Fir.Wasm.Emit.ResidentArray
open Fir.Wasm.Emit.ResidentArray (trustedSetCallSiteRewrite trustedSetBangCallSiteRewrite)
open private checkedDecrementLocalCalls from Fir.Wasm.Emit.ResidentRelease

theorem valid_array :
    ResidentArray.trustedCallSiteRewrites.toList.all (fun r => valid r.body) = true := by
  simp [ResidentArray.trustedCallSiteRewrites, trustedSetCallSiteRewrite, trustedSetBangCallSiteRewrite,
    decodeTrustedNaturalIndex, elementAddressFor, ResidentArray.storeObjectWord,
    ResidentRelease.checkedDecrementLocal, checkedDecrementLocalCalls, ResidentRelease.equalsConst,
    List.range_succ, valid, Linker.flows, Linker.flowsOne, targets, targetsOne, stable]
  have dec : isHelper ResidentRelease.decrementOnceName = true :=
    isHelper_of_simple "fir_dec_once" (by decide) (by decide_names)
  suffices pair : isHelper (ResidentNumeric.externalName `Array.set) = true ∧
      isHelper (ResidentNumeric.externalName `Array.set!) = true from ⟨⟨dec, pair.1⟩, dec, pair.2⟩
  rw [residentNumeric_extName_eq "Array" "set" "Array_set"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    residentNumeric_extName_eq "Array" "set!" "Array_set!"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact ⟨isHelper_of_simple _ (by decide_names) (by decide_names), isHelper_of_simple _ (by decide_names) (by decide_names)⟩

end

section
open private shiftRightCallSiteRewrite boxImmediateRaw from Fir.Wasm.Emit.ResidentNatShift

theorem valid_shift :
    ResidentNatShift.callSiteRewrites.toList.all (fun r => valid r.body) = true := by
  simp [ResidentNatShift.callSiteRewrites, shiftRightCallSiteRewrite, boxImmediateRaw, valid,
    Linker.flows, Linker.flowsOne, targets, targetsOne, stable]
  exact isHelper_of_simple "fir_ext_Nat_shiftRight" (by decide) (by decide_names)

end

section
open private ofNatCallSiteRewrite toNatCallSiteRewrite boxImmediateUSize from Fir.Wasm.Emit.ResidentUSize

theorem valid_usize :
    ResidentUSize.callSiteRewrites.toList.all (fun r => valid r.body) = true := by
  simp [ResidentUSize.callSiteRewrites, ofNatCallSiteRewrite, toNatCallSiteRewrite, boxImmediateUSize,
    valid, Linker.flows, Linker.flowsOne, targets, targetsOne, stable]
  change isHelper (ResidentNumeric.externalName `USize.ofNat) = true ∧
    isHelper (ResidentNumeric.externalName `USize.toNat) = true
  rw [residentNumeric_extName_eq "USize" "ofNat" "USize_ofNat"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    residentNumeric_extName_eq "USize" "toNat" "USize_toNat"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact ⟨isHelper_of_simple _ (by decide_names) (by decide_names), isHelper_of_simple _ (by decide_names) (by decide_names)⟩

end

end FirTalos.Linking.Joint.ProbeFlow
