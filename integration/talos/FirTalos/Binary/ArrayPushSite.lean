import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.ArrayPushRun
import FirTalos.Binary.ArrayWriteSite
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
      (arrayWriteOutOfLineMake (· = ``Array.push)) (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site
    l row imp orig at_ t covered fs made moved _ nMod T start tables j q hit
    V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  have hNm : nm = ``Array.push := typed.1
  subst nm
  have own : ArrayWriteOutOfLineDecl ``Array.push := .inr (.inr (.inl rfl))
  obtain ⟨key, _, i, adapted, rfl, hAdaptExact, hFunc⟩ :=
    decoded_wrapper site orig eq own rfl made moved hit
  obtain ⟨erasedBorrow, declared⟩ := typed.2
  obtain ⟨op, name, sig, ordinary, atHost, one⟩ :=
    site.called (r := pushRow erasedBorrow) orig at_ key declared (kind := .object) rfl
  have hClosedN : nMod.imports = [] := by simp [nMod, translated, site.bytes.closed]
  have hEmittedN : FirTalos.ExecSteps.Emitted nMod := translated_emitted site.bytes
  have hMem32N : nMod.memIs64 = false := by
    simp [nMod, translated, Wasm.Module.memIs64, site.frontier.memory]
  obtain ⟨allocIdx, hAllocCall⟩ := callIndex_of_same_contains
    (callee := allocateName) (.refl _) hAdaptExact (by decide)
  obtain ⟨oomIdx, hOomCall⟩ := callIndex_of_same_contains
    (callee := oomTrapName) (.refl _) hAdaptExact (by decide)
  obtain ⟨recycleIdx, hRecycleCall⟩ := callIndex_of_same_contains
    (callee := recycleName) (.refl _) hAdaptExact (by decide)
  obtain ⟨incIdx, hIncCall⟩ := callIndex_of_same_contains
    (callee := incrementOnceName) (.refl _) hAdaptExact (by decide)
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
