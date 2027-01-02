import FirTalos.Binary.NatDivInline

/-! # The joint remainder operation under the remaining loop obligations -/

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

open private target_of_external_slot findFVar_mem_prefix_eq findFVar_bounds
  find?_func_of_mem_valid from FirTalos.Binary.JointNatBitwise

theorem mod_operates (narrow : Narrow false) :
    Operates tableHostIn (fun mod t => ∃ n, t = .declaration n ∧ NatMod.Typed mod n)
      (code false) scratch := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.mod := by
      have eq' : targetOf art.source row = .declaration ``Nat.mod := eq
      unfold targetOf at eq'
      split at eq'
      · next k => cases eq'; exact k
      · cases eq'
    have teq : t = .declaration ``Nat.mod := eq
    rw [teq] at made clean
    obtain ⟨hBodyEq, rfl⟩ := made
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨f, gf, L, atF, memG, placed, calls, hIns⟩ :=
      target_of_external_slot site.compiled site.imports.base srcAt key hit
    change c (.declaration ``Nat.mod) = modCallSiteRewrite.body at hBodyEq
    rw [hBodyEq] at hIns
    have hStillBody : Linker.regl ρ modCallSiteRewrite.body = modCallSiteRewrite.body := by
      simp [modCallSiteRewrite, binaryPrefix, binaryImmediateTest, boxImmediatePayload, ResidentBigNumeric.immediateNaturalPayload, binaryFallback,
        Linker.regl, Linker.reglOne]
    rw [hStillBody] at hIns
    obtain ⟨leftIdx,rightIdx,lp,rp,resIdx,i,hL,hR,hlp,hrp,hRes,hCall,hNeLR,lne,pne,hShape⟩ :=
      decode hIns
    obtain ⟨actual,fn,same,adapt,func,⟨inst⟩⟩ := at_site (q := false) site srcAt key hTwo moved hCall
    obtain ⟨extra, hExtra⟩ := placed.locals
    have hLocLe : f.locals.size ≤ gf.locals.size := by
      have hLen := congrArg List.length hExtra
      simp only [Linker.slots, List.length_map, List.length_append, Array.length_toList] at hLen; omega
    have hPrefixEq : (gf.params.toList ++ gf.locals.toList).map (·.1) =
        (f.params.toList ++ f.locals.toList).map (·.1) ++ extra.map (·.1) := by
      have hMap := congrArg (List.map (·.1)) hExtra
      simp only [Linker.slots, List.map_append, List.map_map, Function.comp_def] at hMap
      rw [List.map_append, List.map_append, placed.params, hMap, List.append_assoc]
    have hCleanF := clean f (Array.mem_of_getElem? atF) calls
    have hNoV : ∀ v ∈ scratch (.declaration ``Nat.mod),
        ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ v := fun v hv e he =>
      (List.mem_append.mp he).elim
        (fun h => fun eq => hCleanF.1 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
        (fun h => fun eq => hCleanF.2 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
    have bounds {v : FVarId} {idx : Nat} (hv : v ∈ scratch (.declaration ``Nat.mod))
        (lookup : FirTalos.findFVar? (gf.params.toList ++ gf.locals.toList) v = some idx) :
        f.params.size + f.locals.size ≤ idx ∧ idx < f.params.size + gf.locals.size := by
      constructor
      · simpa using findFVar_mem_prefix_eq _ _ _ _ _ hPrefixEq (hNoV v hv) lookup
      · have := findFVar_bounds _ _ _ lookup
        rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this
        exact this
    obtain ⟨Llo,Lhi⟩ := bounds (by simp [scratch]) hL
    obtain ⟨Rlo,Rhi⟩ := bounds (by simp [scratch]) hR
    obtain ⟨Reslo,Reshi⟩ := bounds (by simp [scratch]) hRes
    obtain ⟨lplo,lphi⟩ := bounds (by simp [scratch]) hlp
    obtain ⟨rplo,rphi⟩ := bounds (by simp [scratch]) hrp
    have hFindG : art.linked.functions.find? (·.name == f.name) = some gf := by
      rw [← placed.name]; exact find?_func_of_mem_valid site.bytes.valid memG
    have hShapeT : T.shape j = ⟨f.params.size + f.locals.size, gf.locals.size - f.locals.size⟩ := by
      simp [T, Linker.table, atF, hFindG]
    rw [hShape, hShapeT]
    exact mod_operation site orig at_ key hTwo inst narrow same adapt func store mode
      Llo (by dsimp only; omega) Rlo (by dsimp only; omega) Reslo (by dsimp only; omega)
      lplo (by dsimp only; omega) rplo (by dsimp only; omega) lne pne hNeLR

end FirTalos.Binary.NatDivGeneric
