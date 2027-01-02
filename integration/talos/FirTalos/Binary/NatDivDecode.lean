import FirTalos.Binary.NatDivSite

/-! # Decode the five reserved scratch slots in the remainder rewrite -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivGeneric

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Linking.NatMulDiv
open private modCallSiteRewrite inlineLeftLocal inlineRightLocal inlineResultLocal
  inlineLeftPayloadLocal inlineRightPayloadLocal boxImmediatePayload binaryImmediateTest
  binaryFallback binaryPrefix from Fir.Wasm.Emit.ResidentNatArithmetic
open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (callSiteRewritesForStep)
open private policy_has_natArithmetic findFVar_inj_of_ne
  from FirTalos.Binary.JointNatBitwise

def scratch : CallTarget → List FVarId
  | .declaration `Nat.mod =>
    [inlineLeftLocal, inlineRightLocal, inlineLeftPayloadLocal, inlineRightPayloadLocal, inlineResultLocal]
  | _ => []

theorem reserved {t : CallTarget} {v : FVarId} (mem : v ∈ scratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  unfold scratch at mem
  split at mem
  · refine ⟨.natArithmeticAvailable, policy_has_natArithmetic art entries,
      modCallSiteRewrite, ?_, rfl, ?_⟩
    · simp [callSiteRewritesForStep, callSitePolicyForStep, ResidentNatArithmetic.callSiteRewrites]
    · simp only [modCallSiteRewrite, Array.mem_def, Array.toList_map, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      exact mem
  · cases mem

set_option maxHeartbeats 800000 in
theorem decode {out : FwModule} {g : FwFunction} {L : FirTalos.LabelContext} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L modCallSiteRewrite.body = .ok q) :
    ∃ leftIdx rightIdx lp rp resIdx i,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineLeftLocal = some leftIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineRightLocal = some rightIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineLeftPayloadLocal = some lp ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineRightPayloadLocal = some rp ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration (publicFn false).name) = some i ∧
      leftIdx ≠ rightIdx ∧ leftIdx ≠ rp ∧ lp ≠ rp ∧
      q = modCallSiteProgram i leftIdx rightIdx lp rp resIdx := by
  let ls := g.params.toList ++ g.locals.toList
  have nameEq : ResidentNatArithmetic.externalName `Nat.mod = (publicFn false).name := rfl
  simp only [modCallSiteRewrite,binaryPrefix,binaryImmediateTest,binaryFallback,
    ResidentBigNumeric.immediateNaturalPayload,boxImmediatePayload,List.cons_append,List.nil_append,
    FirTalos.instructions,FirTalos.instruction,nameEq,Bind.bind, Except.bind,pure,Except.pure] at hCode
  cases hR : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineRightLocal with
  | none => simp only [hR] at hCode; cases hCode
  | some rightIdx =>
  simp only [hR] at hCode
  cases hL : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineLeftLocal with
  | none => simp only [hL] at hCode; cases hCode
  | some leftIdx =>
  simp only [hL] at hCode
  cases hRP : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineRightPayloadLocal with
  | none => simp only [hRP] at hCode; cases hCode
  | some rp =>
  simp only [hRP] at hCode
  cases hRes : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineResultLocal with
  | none => simp only [hRes] at hCode; cases hCode
  | some resIdx =>
  simp only [hRes] at hCode
  cases hLP : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineLeftPayloadLocal with
  | none => simp only [hLP] at hCode; cases hCode
  | some lp =>
  simp only [hLP] at hCode
  cases hCall : FirTalos.callIndex? out (.declaration (publicFn false).name) with
  | none => simp only [hCall] at hCode; cases hCode
  | some i =>
  simp only [hCall] at hCode
  cases hCode
  exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,
    findFVar_inj_of_ne _ (by intro h; injection h with h; exact absurd h (by decide)) hL hR,
    findFVar_inj_of_ne _ (by intro h; injection h with h; exact absurd h (by decide)) hL hRP,
    findFVar_inj_of_ne _ (by intro h; injection h with h; exact absurd h (by decide)) hLP hRP,rfl⟩

end FirTalos.Binary.NatDivGeneric
