import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.ArrayPushRun
import FirTalos.Binary.ArrayPushService
import FirTalos.Binary.ClosureRecycler

/-!
# Linking the private Array.push helper at a called import

Decode the wrapper and its callees once. The shared operation rule then
covers all host results at that site, including marked exhaustion.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayPushSite

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperExports FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.LinkerStringRead (callIndex_of_same_contains)
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Linking.Joint.ArrayWrite FirTalos.Linking.Joint.ArrayAlloc
open Fir.Wasm.Emit.ResidentAllocator (allocateName oomTrapName recycleName)
open Fir.Wasm.Emit.ResidentReferenceCount (incrementOnceName)
open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount

/-- From successful helper execution to every linked call site. The
exhausted branch uses the same decoded allocator and trap function. -/
theorem arrayPushOperates (service : Served callPrimitives
    (fun m => arrayWriteHostIn #[] m) ArrayPushTyped) :
    Operates (fun m => arrayWriteHostIn #[] m)
      (fun m t => ∃ n, t = .declaration n ∧ ArrayPushTyped m n)
      arrayWriteOutOfLineMutMake (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site
    l row imp orig at_ t covered fs made moved _ nMod T start tables j q hit
    V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  have key : row.key = .external nm := by
    have eq : targetOf art.source row = .declaration nm := eq
    unfold targetOf at eq
    split at eq
    · next k => cases eq; exact k
    · cases eq
  have teq : t = .declaration nm := eq
  rw [teq] at made
  obtain ⟨nm', hMadeTarget, _, call, hMadeFs⟩ := made
  have hNmEq : nm' = nm := by cases hMadeTarget; rfl
  subst nm'
  subst fs
  have hNm : nm = ``Array.push := typed.1
  subst nm
  have hOwn : ArrayWriteOutOfLineMutOwn ``Array.push := .inl rfl
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨kFn, adapted, atIndex, memK, eqK, hAdapt, hFunc⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved (arrayWriteHelper ``Array.push) (by simp)
    ⟨kFn, memK, eqK⟩
  have hInvMain := arrayWriteOwnHelpers_invariants (.inl (arrayWriteOutOfLineMutOwn_to_outOfLine hOwn))
    (arrayWriteHelper ``Array.push) (by simp [arrayWriteHelper, arrayWriteOwnHelpers])
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move hInvMain.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨erasedBorrow, declared⟩ := typed.2
  obtain ⟨op, name, sig, ordinary, atHost, one⟩ :=
    site.called (r := pushRow erasedBorrow) orig at_ key declared (kind := .object) rfl
  have hClosedN : nMod.imports = [] := by simp [nMod, translated, site.bytes.closed]
  have hEmittedN : FirTalos.ExecSteps.Emitted nMod := translated_emitted site.bytes
  have hMem32N : nMod.memIs64 = false := by
    simp [nMod, translated, Wasm.Module.memIs64, site.frontier.memory]
  have hLastRet : (arrayWriteHelper ``Array.push).body.getLast? = some .ret := rfl
  have hAdaptExact : FirTalos.function art.linked (arrayWriteHelper ``Array.push) = .ok adapted := by
    rw [← function_same same hLastRet]; exact hAdapt
  obtain ⟨allocIdx, hAllocCall⟩ := callIndex_of_same_contains
    (callee := allocateName) same hAdapt (by decide)
  obtain ⟨oomIdx, hOomCall⟩ := callIndex_of_same_contains
    (callee := oomTrapName) same hAdapt (by decide)
  obtain ⟨recycleIdx, hRecycleCall⟩ := callIndex_of_same_contains
    (callee := recycleName) same hAdapt (by decide)
  obtain ⟨incIdx, hIncCall⟩ := callIndex_of_same_contains
    (callee := incrementOnceName) same hAdapt (by decide)
  obtain ⟨gAlloc, gOom, hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩ :=
    site_allocator_and_oom_decoded site site.bytes.closed hAllocCall hOomCall
  have hKeptInc := compiled_incrementOnce_ships site.compiled
  have hIncThere : ∃ f ∈ art.linked.functions, f.name = incrementOnceName := by
    obtain ⟨jInc, hLtInc, hEqInc, _⟩ :=
      FirTalos.Linker.defined_target hIncCall (by simp [site.bytes.closed])
    injection hEqInc with hEqInc
    exact ⟨_, Array.getElem_mem hLtInc, hEqInc.symm⟩
  obtain ⟨kInc, memInc, hIncSame⟩ := hKeptInc incrementOnceFunction (by simp) hIncThere
  have hRows := decoded_rows site.bytes
  obtain ⟨iInc, gInc, hIdxInc, hFoundInc, hAdaptInc⟩ :=
    found_by_name hRows site.bytes.closed memInc
  rw [hIncSame.name, show incrementOnceFunction.name = incrementOnceName from rfl, hIncCall]
    at hIdxInc
  cases hIdxInc
  have hRecycler : ClosureRecycler art.linked nMod g :=
    compiled_closure_recycler site.compiled site.bytes site.frontier
  have code : FirTalos.Binary.ArrayPushFailure.Decoded art.linked nMod g i
      oomIdx allocIdx recycleIdx incIdx adapted gAlloc gOom :=
    ⟨hClosedN, hMem32N, hOomCall, hAllocCall, hRecycleCall, hIncCall, hAdaptExact,
      hFunc, hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩
  refine operation_of_step store mode hClosedN hEmittedN hFunc at_ one atHost ordinary ?_
  intro a b args lanes tail rel dec here
  have dec : decodePhysicalLanes 0 [.erased, .object, .tobject] args = .ok lanes := by
    rw [sig] at dec
    exact dec
  obtain ⟨erased, _, _, rfl, rfl, rest₁⟩ := decode_word_head rfl dec
  obtain ⟨source, _, _, rfl, rfl, rest₂⟩ := decode_word_head rfl rest₁
  obtain ⟨value, _, _, rfl, rfl, done⟩ := decode_word_head rfl rest₂
  obtain ⟨rfl, rfl⟩ := decode_words_done done
  have name : op.name = ``Array.push := name
  have mapped : [LaneValue.word32 erased, .word32 source, .word32 value].toArray.map
      ConcreteValue.ofLaneValue = #[.word32 erased, .word32 source, .word32 value] := by
    simp [ConcreteValue.ofLaneValue]
  rw [name, mapped] at here ⊢
  exact FirTalos.Binary.ArrayPushRun.step (mod := mod) (tables := tables) (tail := tail) (erased := erased)
    (source := source) (w := value) code hRecycler ⟨kInc, hIncSame, hAdaptInc⟩ hFoundInc
    store.writing store.allocating rel here rfl (service.no_refusal site.program typed here _)

end FirTalos.Linking.Joint.ArrayPushSite
