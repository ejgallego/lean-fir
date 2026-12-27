import FirTalos.Binary.ClosurePlacement
import FirTalos.Binary.ClosureImports
import FirTalos.Binary.ClosureSlots

/-! A shared layout for core operations and closure application. -/
set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm (RuntimeOp)
open Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementFunction)
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Linker (Falls Layout)
open private prepare_preserves_storage from FirTalos.Binary.HostedClosureStart
open private lowerWithTailCalls_empty_storage from FirTalos.Binary.BinaryScalarContract
open private availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private rewrite operation from Fir.Wasm.Emit.BinaryNames

private theorem prepare_closure_ops {m : Fir.Wasm.Module}
    (h : ∀ i ∈ m.imports, ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op ∨ ClosureOps op)) :
    ∀ i ∈ (prepare m).imports, ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op ∨ ClosureOps op) := by
  unfold prepare
  dsimp only
  split
  · exact h
  intro i mem
  simp only [rewrite] at mem
  obtain ⟨j, memJ, rfl⟩ := Array.mem_map.mp mem
  obtain ⟨op, key, one⟩ := h j memJ
  rw [key]
  refine ⟨_, rfl, ?_⟩
  rcases one with non | (direct | ⟨fn, ar, fixed, fields, result, rfl⟩) | (projection | matcher)
  · have fixed : ∀ ren, operation ren op = op := fun ren => nonAllocating_operation_fixed ren non
    rw [fixed]
    exact .inl non
  · refine .inr (.inl (.inl ?_))
    rcases direct with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first
      | exact .inl ⟨_, _, _, rfl⟩
      | exact .inr (.inl ⟨_, _, rfl⟩)
      | exact .inr (.inr ⟨_, _, rfl⟩)
  · exact .inr (.inl (.inr ⟨_, _, _, _, _, rfl⟩))
  · obtain ⟨_, _, _, _, _, rfl, suffix⟩ := isClosureProj_iff.mp projection
    exact .inr (.inr (.inl (isClosureProj_iff.mpr ⟨_, _, _, _, _, rfl, suffix⟩)))
  · obtain ⟨_, _, _, rfl⟩ := isClosureMatch_iff.mp matcher
    exact .inr (.inr (.inr (isClosureMatch_iff.mpr ⟨_, _, _, rfl⟩)))

/-- The core operations and the generated closure calls all use this
layout's code map and global renaming. -/
structure ClosureLayout (art : BinaryArtifact) (c : Linker.Code) (ρ : Nat → Nat) : Prop where
  layout : Layout (prepare art.source) art.linked c ρ
  fixedGlobals : ρ = id
  projections : Resolved (ClosureProjsAt (fun obj rem => obj = 1 ∧ rem = 2))
    IsClosureProj art.linked c ρ
  matchers : Resolved (ClosureMatches (prepare art.source).closureDispatch)
    IsClosureMatch art.linked c ρ
  rows : ∀ j l srcImp op q,
    (Linker.table (prepare art.source) art.linked c ρ).code j l q →
    art.source.imports[l]? = some srcImp → srcImp.key = .runtime op →
    CoreOpSpec art ((Linker.table (prepare art.source) art.linked c ρ).shape j) op q ∨
      (ClosureOps op ∧ op ∈ art.source.runtimeOperations ∧
        FirTalos.callIndex? (prepare art.source)
          (.runtime (FirTalos.Renaming.renOp (reference art.source) op)) = some l)

/-- Derive the layout, core operation semantics and closure call indices
from successful compilation. The release pass must preserve the prepared
functions. The operation bound is on the original imports. -/
theorem compiled_closure_layout {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art)
    (empty : art.source.initializers = #[])
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      (NonAllocatingOps op ∨ AllocatingOps op ∨ ClosureOps op))
    (unchanged : ∀ f ∈ (prepare art.source).functions,
      specializeCheckedDecrementFunction f = f) :
    ∃ c ρ, ClosureLayout art c ρ := by
  have rt : RuntimeOnly art.source := fun i hi =>
    let ⟨op, hKey, _⟩ := ops i hi
    ⟨op, hKey⟩
  obtain ⟨dRep, hLinked⟩ := FirTalos.Linker.compiled_link ok
  obtain ⟨_, hg, hi⟩ := prepare_preserves_storage empty
  have globals := hg.trans (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source ok)).2.1
  obtain ⟨pMod, s, install, front, c, ρ, shape, non, alloc, projection, matcher,
      ⟨x, ready, l, _, _, _, places⟩, falls⟩ :=
    link_all_core_with_closures_at (P := fun obj rem => obj = 1 ∧ rem = 2)
      rfl (closed_before_allocator _ _) (closureSlotReadyAt_invariant #[])
      (fun p s first front => closureSlotReadyAt_start (prepare art.source)
        ((front_rest front).1.trans ((install_rest first).1.trans hi))
        ((front_rest front).2.trans ((install_rest first).2.trans globals)))
      (fun h => ⟨h.here, by rw [h.here]; rfl⟩) hLinked
  have fixedGlobals : ρ = id := by
    obtain ⟨live, kept⟩ := places.kept
    have xi := ready.1
    have li : l.initializers = #[] := by simp [kept, xi]
    funext i
    simpa [Fir.Wasm.Module.cacheGlobalCount, xi, li] using
      places.runtime i (by simp [Fir.Wasm.Module.cacheGlobalCount, xi])
  have rtPrep : RuntimeOnly (prepare art.source) :=
    FirTalos.Linker.prepare_runtimeOnly rt
  have ⟨_, _, _, rtP⟩ := FirTalos.Linker.installed_of_runtimeOnly rtPrep install
  have hUnchRef : ∀ f ∈ (prepare art.source).functions,
      specializeCheckedDecrementFunction
        (ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy art entries).steps pMod) f) =
      ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy art entries).steps pMod) f := by
    intro f memF
    rw [Binary.RuntimeDecrementBridge.refineFunctionLocals_eq_self_of_no_refinement _
      (Binary.RuntimeDecrementBridge.availableCallSiteRewrites_no_refinement_of_runtimeOnly rtP _)]
    exact unchanged f memF
  have hFalls : ∀ op, (∃ i ∈ (prepare art.source).imports, i.key = .runtime op) →
      Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
    rintro op ⟨imp, hImpMem, hKey⟩
    obtain ⟨op', hKey', placed⟩ := prepare_closure_ops ops imp hImpMem
    rw [hKey] at hKey'
    cases hKey'
    exact falls op placed
  have layout : Layout (prepare art.source) art.linked c ρ :=
    FirTalos.Linker.layout_of_runtime_shape ok empty rt install front shape hUnchRef hFalls
  obtain ⟨rows, decoded, hDec⟩ := compileBinaryArtifact_decodes ok
  refine ⟨c, ρ, layout, fixedGlobals, projection, matcher, ?_⟩
  intro j l srcImp op q hit found key
  obtain ⟨op', key', one⟩ := ops srcImp (Array.mem_of_getElem? found)
  rw [key] at key'
  cases key'
  rcases one with plain | allocating | closure
  · exact .inl (coreOpSpec_of_nonAllocating_hit hDec rt non hit found key plain
      (FirTalos.Linker.getTagCallersClean_of_compiled ok empty rt))
  · exact .inl (allocating_coreOpSpec ok alloc allocating found key hit)
  · have valid := Coverage.validateModule_of_lowerWithTailCalls_success
      (compileBinaryArtifact_source ok)
    exact .inr ⟨closure, validated_runtime_import_mem valid (Array.mem_of_getElem? found) key,
      compiled_prepared_runtime_import_index ok found key⟩

end FirTalos.Linking
