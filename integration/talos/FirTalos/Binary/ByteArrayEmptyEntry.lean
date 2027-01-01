import FirTalos.Binary.ByteArrayEmptyRun
import FirTalos.Binary.ByteArrayEmptyService
import FirTalos.Binary.ByteArrayEmptySite
import FirTalos.Binary.JointRows

/-!
# `ByteArray.emptyWithCapacity` in the owned joint table

Assembles the unconditional `HelperEntry callPrimitives callHost` for
`ByteArray.emptyWithCapacity` at Lean `v4.37.1`'s LCNF impure signature
`(c : @& Nat) → ByteArray`, using the capacity-preserving host `byteArrayEmptyHostIn`
(`emptyBytesReply`) and the linked Wasm helper `ResidentByteArray.emptyWithCapacityFunction`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArrayEmpty

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Linking.Joint.ArrayAlloc (site_allocator_and_oom_decoded)
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.LinkerStringRead (callIndex_of_same_contains kept_func_at)
open FirTalos.Binary.ByteArrayEmptyRun
open Fir.Wasm.Emit.ResidentAllocator (allocateName oomTrapName)

/-- Each import of `ByteArray.emptyWithCapacity` executes `ResidentByteArray.emptyWithCapacityFunction`
and matches `byteArrayEmptyHostIn` across reuse, bump allocation, and marked OOM traps. -/
theorem byteArrayEmptyOperates :
    Operates byteArrayEmptyHostIn (fun m t => ∃ n, t = .declaration n ∧ ByteArrayEmptyTyped m n)
      byteArrayEmptyMake (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site
    l row imp orig at_ t covered fs made moved _ nMod T start tables j q hit
    V R view full cut ends env' store mode
  obtain ⟨nm, eq, hEqNm, declared⟩ := covered
  subst hEqNm
  have key : row.key = .external ``ByteArray.emptyWithCapacity := by
    have eq' : targetOf art.source row = .declaration ``ByteArray.emptyWithCapacity := eq
    unfold targetOf at eq'
    split at eq'
    · next k => cases eq'; exact k
    · cases eq'
  rw [eq] at made
  obtain ⟨_, call, rfl⟩ := made
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨k, adapted, atIndex, memK, namedK, hAdaptK, hFunc⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved ResidentByteArray.emptyWithCapacityFunction (by simp) ⟨k, memK, namedK⟩
  have hInvEmpty := byteArrayEmptyHelpers_invariants ResidentByteArray.emptyWithCapacityFunction
    (by simp [byteArrayEmptyHelpers])
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move hInvEmpty.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  have hLastEmpty : ResidentByteArray.emptyWithCapacityFunction.body.getLast? = some .ret := rfl
  have hAdaptExact : FirTalos.function art.linked ResidentByteArray.emptyWithCapacityFunction = .ok adapted := by
    rw [← function_same same hLastEmpty]; exact hAdaptK
  obtain ⟨op, name, sig, ordinary, atHost, one⟩ :=
    site.called (r := byteArrayEmptyRow) orig at_ key declared (kind := .object) rfl
  have hClosedN : nMod.imports = [] := by simp [nMod, translated, site.bytes.closed]
  have hEmittedN : FirTalos.ExecSteps.Emitted nMod := translated_emitted site.bytes
  have hMem32N : nMod.memIs64 = false := by
    simp [nMod, translated, Wasm.Module.memIs64, site.frontier.memory]
  have hNotPan : ResidentPanicReport.isPanicImport row = false := by
    obtain ⟨e, attr, found, ext, emitted⟩ :=
      FirTalos.Binary.ExternalWords.sourceExternal_of_key site.program.accepted site.compiled (Array.mem_of_getElem? srcAt) key
    obtain ⟨e', attr', found', ext', quiet, _⟩ := declared
    cases found.symm.trans found'
    cases ext.symm.trans ext'
    have hName : e.name = ``ByteArray.emptyWithCapacity := by
      simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
    exact FirTalos.Binary.ExternalWords.isPanicImport_false_of_externalImport ext emitted (hName ▸ quiet)
  have hKept := compiled_byteArrayEmptyHelpers_ships site.compiled srcAt key hNotPan
  obtain ⟨oomIdx, hOomCall⟩ := callIndex_of_same_contains (callee := oomTrapName)
    (.refl _) hAdaptExact (by decide)
  obtain ⟨baAllocIdx, hBaAllocCall⟩ := callIndex_of_same_contains (callee := ResidentByteArray.allocateName)
    (.refl _) hAdaptExact (by decide)
  obtain ⟨retypeIdx, hRetypeCall⟩ := callIndex_of_same_contains (callee := ResidentByteArray.retypeObjectName)
    (.refl _) hAdaptExact (by decide)
  obtain ⟨_, gBaAlloc, sameBaAlloc, hAdaptBaAlloc, hFuncBaAlloc⟩ :=
    kept_func_at (f := ResidentByteArray.allocateFunction) site.bytes hKept
      (by simp [byteArrayEmptyHelpers]) hBaAllocCall
  have hAdaptBaAllocExact : FirTalos.function art.linked ResidentByteArray.allocateFunction = .ok gBaAlloc := by
    rw [← function_same sameBaAlloc rfl]; exact hAdaptBaAlloc
  obtain ⟨expIdx, hExpCall⟩ := callIndex_of_same_contains (callee := ResidentByteArray.expectedAllocationName)
    sameBaAlloc hAdaptBaAlloc (by decide)
  obtain ⟨allocIdx, hAllocCall⟩ := callIndex_of_same_contains (callee := allocateName)
    sameBaAlloc hAdaptBaAlloc (by decide)
  obtain ⟨_, gExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentByteArray.expectedAllocationFunction) site.bytes hKept
      (by simp [byteArrayEmptyHelpers]) hExpCall
  have hAdaptExpExact : FirTalos.function art.linked ResidentByteArray.expectedAllocationFunction = .ok gExp := by
    rw [← function_same sameExp rfl]; exact hAdaptExp
  obtain ⟨_, gRetype, sameRetype, hAdaptRetype, hFuncRetype⟩ :=
    kept_func_at (f := ResidentByteArray.retypeObjectFunction) site.bytes hKept
      (by simp [byteArrayEmptyHelpers]) hRetypeCall
  have hAdaptRetypeExact : FirTalos.function art.linked ResidentByteArray.retypeObjectFunction = .ok gRetype := by
    rw [← function_same sameRetype rfl]; exact hAdaptRetype
  obtain ⟨gAlloc, gOom, hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩ :=
    site_allocator_and_oom_decoded site hAllocCall hOomCall
  have code : Decoded art.linked nMod g i oomIdx expIdx baAllocIdx allocIdx retypeIdx
      adapted gBaAlloc gExp gRetype gAlloc gOom :=
    ⟨hClosedN, hMem32N, hOomCall, hExpCall, hBaAllocCall, hAllocCall, hRetypeCall,
      hAdaptExact, hFunc, hAdaptBaAllocExact, hFuncBaAlloc, hAdaptExpExact, hFuncExp,
      hAdaptRetypeExact, hFuncRetype, hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩
  refine operation_of_step store mode hClosedN hEmittedN hFunc at_ one atHost ordinary ?_
  intro a b args lanes tail rel dec here
  have dec : decodePhysicalLanes 0 [.tobject] args = .ok lanes := by
    rw [sig] at dec
    exact dec
  obtain ⟨wc, _, _, rfl, rfl, done⟩ := decode_word_head rfl dec
  obtain ⟨rfl, rfl⟩ := decode_words_done done
  have hNameOp : op.name = ``ByteArray.emptyWithCapacity := name
  have mapped : [LaneValue.word32 wc].toArray.map ConcreteValue.ofLaneValue = #[.word32 wc] := by
    simp [ConcreteValue.ofLaneValue]
  rw [hNameOp, mapped] at here ⊢
  have accepted := byteArrayEmpty_served.no_refusal site.program ⟨rfl, declared⟩ here a.host.runtime.world
  obtain ⟨cap, obs, ran⟩ := observe_cap_of_typed here rfl accepted
  dsimp only at accepted ⊢
  rw [← ran] at accepted ⊢
  exact FirTalos.Binary.ByteArrayEmptyRun.step (tail := tail) code store.allocating rel obs accepted

/-- **Unconditional `HelperEntry callPrimitives callHost`** for `ByteArray.emptyWithCapacity`. -/
noncomputable def entry : HelperEntry callPrimitives callHost :=
  let base : HelperEntry callPrimitives byteArrayEmptyHostIn := {
    covers m t := ∃ n, t = .declaration n ∧ ByteArrayEmptyTyped m n
    owns t := t = .declaration ``ByteArray.emptyWithCapacity
    owned := fun ⟨_, eq, hNm, _⟩ => by rw [eq, hNm]
    make := byteArrayEmptyMake
    scratch _ := []
    reserved := by rintro _ _ h; cases h
    names := by rintro _ _ ⟨_, eq, rfl, _⟩ ⟨_, bad⟩; cases eq; cases bad
    ordinary := by
      rintro m n d attr ⟨_, eq, rfl, _, _, known, other, quiet, _⟩ found ext
      cases eq
      cases Option.some.inj (found.symm.trans known)
      cases ext.symm.trans other
      exact quiet
    free := by
      rintro _ _ _ _ ⟨_, _, rfl⟩ f hf
      rw [List.mem_singleton.mp hf]
      exact (byteArrayEmptyHelpers_invariants ResidentByteArray.emptyWithCapacityFunction
        (by simp [byteArrayEmptyHelpers])).free
    falls := by
      rintro _ _ _ _ ⟨_, rfl, _⟩
      simp [Linker.Falls, Linker.flows, Linker.flowsOne]
    served := {
      total := fun w prog ⟨_, eq, sig⟩ => by cases eq; exact byteArrayEmpty_served.total w prog sig
      related := fun prog ⟨_, eq, sig⟩ => by cases eq; exact byteArrayEmpty_served.related prog sig }
    installed := byteArrayEmptyInstalled
    operates := byteArrayEmptyOperates }
  base.move (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) byteArrayEmpty_same

end FirTalos.Linking.Joint.ByteArrayEmpty
