import FirTalos.Binary.ArrayEmptyRun
import FirTalos.Binary.ArrayAllocService
import FirTalos.Binary.ArrayWriteSite

/-!
# The two empty-array constructors in the owned table

Recover the capacity helper from the same resident group as the wrapper.
Both wrappers have the same physical arguments and the host borrows the
capacity, even when it is a heap-backed natural.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ArrayAlloc

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint.ArrayWrite
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.LinkerStringRead (callIndex_of_same_contains kept_func_at)
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Binary.ArrayEmptyObserve
open Fir.Wasm.Emit.ResidentAllocator (allocateName oomTrapName)

theorem arrayAllocOwn_to_outOfLine {n : Name} (h : ArrayAllocOwn n) : ArrayWriteOutOfLineDecl n := by
  rcases h with rfl | rfl
  · exact .inr (.inl rfl)
  · exact .inl rfl

/-- Each import executes a real wrapper, including the marked trap on
capacity overflow or memory exhaustion. -/
theorem arrayAllocOperates :
    Operates arrayAllocHostIn (fun m t => ∃ n, t = .declaration n ∧ ArrayAllocTyped m n)
      (arrayWriteOutOfLineMake ArrayAllocOwn) (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site
    l row imp orig at_ t covered fs made moved _ nMod T start tables j q hit
    V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  obtain ⟨hOwn, erasedBorrow, declared⟩ := arrayAllocTyped_iff.mp typed
  have decl := arrayAllocOwn_to_outOfLine hOwn
  have last : (arrayWriteHelper nm).body.getLast? = some .ret := by
    rcases hOwn with rfl | rfl <;> rfl
  obtain ⟨key, srcAt, i, adapted, rfl, hAdaptExact, hFunc⟩ :=
    decoded_wrapper site orig eq decl last made moved hit
  obtain ⟨op, name, sig, ordinary, atHost, one⟩ :=
    site.called (r := allocRow nm erasedBorrow) orig at_ key declared (kind := .object) rfl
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
    have hName : e.name = nm := by simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
    exact FirTalos.Binary.ExternalWords.isPanicImport_false_of_externalImport ext emitted (hName ▸ quiet)
  have hKeptOwn := compiled_arrayWriteOwnHelpers_ships decl site.compiled srcAt key hNotPan
  obtain ⟨aeIdx, hAECall⟩ := callIndex_of_same_contains (callee := ResidentArray.allocateEmptyName)
    (.refl _) hAdaptExact (by rcases hOwn with rfl | rfl <;> decide)
  obtain ⟨oomIdx, hOomCall⟩ := callIndex_of_same_contains (callee := oomTrapName)
    (.refl _) hAdaptExact (by rcases hOwn with rfl | rfl <;> decide)
  obtain ⟨acAE, adAE, sameAE, hAdaptAE, hFuncAE⟩ :=
    kept_func_at (f := allocateEmptyFn) site.bytes hKeptOwn
      (by rcases hOwn with rfl | rfl <;> simp [arrayWriteOwnHelpers]) hAECall
  have hAdaptAEExact : FirTalos.function art.linked allocateEmptyFn = .ok adAE := by
    rw [← function_same sameAE (by rfl)]; exact hAdaptAE
  obtain ⟨allocIdx, hAllocCall⟩ := callIndex_of_same_contains (callee := allocateName)
    sameAE hAdaptAE (by decide)
  obtain ⟨gAlloc, gOom, hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩ :=
    site_allocator_and_oom_decoded site hAllocCall hOomCall
  have code : FirTalos.Binary.ArrayEmptyRun.Decoded nm art.linked nMod g i
      oomIdx allocIdx aeIdx adapted adAE gAlloc gOom :=
    ⟨hOwn, hClosedN, hMem32N, hOomCall, hAllocCall, hAECall, hAdaptExact, hFunc,
      hAdaptAEExact, hFuncAE, hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩
  refine operation_of_step store mode hClosedN hEmittedN hFunc at_ one atHost ordinary ?_
  intro a b args lanes tail rel dec here
  have dec : decodePhysicalLanes 0 [.erased, .tobject] args = .ok lanes := by
    rw [sig] at dec
    exact dec
  obtain ⟨erased, _, _, rfl, rfl, rest⟩ := decode_word_head rfl dec
  obtain ⟨capW, _, _, rfl, rfl, done⟩ := decode_word_head rfl rest
  obtain ⟨rfl, rfl⟩ := decode_words_done done
  have name : op.name = nm := name
  have mapped : [LaneValue.word32 erased, .word32 capW].toArray.map
      ConcreteValue.ofLaneValue = #[.word32 erased, .word32 capW] := by
    simp [ConcreteValue.ofLaneValue]
  rw [name, mapped] at here ⊢
  have accepted := alloc_served.no_refusal site.program typed here a.host.runtime.world
  obtain ⟨cap, read, ran⟩ := arrayAllocHost_reply_cap here rfl accepted
  dsimp only at accepted ⊢
  rw [← ran] at accepted ⊢
  exact FirTalos.Binary.ArrayEmptyRun.step (tail := tail) (erased := erased)
    code store.allocating rel read accepted

noncomputable def allocEntry : HelperEntry callPrimitives callHost :=
  outOfLineEntry (typed := ArrayAllocTyped) arrayAllocOwn_to_outOfLine
    (by
      intro m n typed
      obtain ⟨own, erased, declared⟩ := arrayAllocTyped_iff.mp typed
      exact ⟨own, allocRow n erased, rfl, declared⟩)
    alloc_served arrayAllocOperates alloc_same

end FirTalos.Linking.Joint.ArrayAlloc
