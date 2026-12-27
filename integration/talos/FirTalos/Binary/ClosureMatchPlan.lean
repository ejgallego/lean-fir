import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.HostedClosureStart

set_option autoImplicit false

namespace FirTalos.Linking

open Fir.Wasm Fir.Wasm.Emit
open Fir.Compiler.Coverage (Fragment)
open Fir.Wasm.Emit.ResidentRuntime (isClosureMatch)
open FirTalos.Linker (bind_ok probeModule)
open private applyStep applySteps from Fir.Wasm.Emit.ResidentLinker
open private heapStartGlobal from Fir.Wasm.Emit.ResidentPanicReport
open private ClosureApplicationGlobals ClosureApplicationGlobals.mk
  existingClosureApplicationGlobals from Fir.Wasm.Emit.ResidentRuntime
open private isClosureApplicationOperation from Fir.Wasm.Emit.ResidentRuntime
open private availableClosedApp_split applySteps_append_ok midPreCacheSteps
  applySteps_preAlloc probe_runtime_fragment allocator_step_globals
  closureProjections_step_globals projection_step_preserves_match match_is_application
  from FirTalos.Binary.HostedClosureStart

/-- Separate the closure matcher pass from its plan prefix and suffix. A live
matcher in the source forces the projection pass to install its two globals,
and the probe preserves both the matcher operation and its descriptor table. -/
theorem closure_probe_match {pre : List ResidentLinker.Step} {s after : Fir.Wasm.Module}
    (empty : s.globals = #[])
    (used : ∃ t ∈ s.runtimeOperations, isClosureMatch t = true)
    (allowed : ∀ t ∈ pre, t = .getTag ∨ t = .isShared ∨
      t = .getObjTagNatAvailable ∨ t = .readProjections)
    (steps : applySteps false
      (pre ++ [.allocator, .closureProjections, .closureMatches] ++ midPreCacheSteps)
      (probeModule s) = .ok after) :
    ∃ before middle,
      (before.runtimeOperations.filter isClosureMatch).isEmpty = false ∧
      existingClosureApplicationGlobals before =
        .ok (ClosureApplicationGlobals.mk (s.cacheGlobalCount + 1) (s.cacheGlobalCount + 2)) ∧
      before.closureDescriptors = s.closureDescriptors ∧
      applyStep false .closureMatches before = .ok middle ∧
      applySteps false midPreCacheSteps middle = .ok after := by
  rw [List.append_assoc] at steps
  obtain ⟨beforePre, preSteps, remainingSteps⟩ := applySteps_append_ok steps
  obtain ⟨preGlobals, preInitializers, preserveMatch⟩ := applySteps_preAlloc allowed preSteps
  rw [List.cons_append, applySteps] at remainingSteps
  obtain ⟨allocated, allocatorStep, remainingSteps⟩ := bind_ok remainingSteps
  have probeGlobals : (probeModule s).globals = #[] := by
    change s.globals = #[]
    exact empty
  have beforePreEmpty : beforePre.globals = #[] := preGlobals.trans probeGlobals
  obtain ⟨allocatedGlobals, allocatedInitializers, allocatedOps, allocatedFunctions⟩ :=
    allocator_step_globals beforePreEmpty allocatorStep
  rw [List.cons_append, applySteps] at remainingSteps
  obtain ⟨before, projectionStep, remainingSteps⟩ := bind_ok remainingSteps
  rw [List.cons_append, applySteps] at remainingSteps
  obtain ⟨middle, matchStep, midSteps⟩ := bind_ok remainingSteps

  obtain ⟨op, opMem, isMatch⟩ := used
  have probeOp : op ∈ (probeModule s).runtimeOperations := by
    change op ∈ s.runtimeOperations
    exact opMem
  have probeFrag := probe_runtime_fragment opMem
  obtain ⟨preOp, preFrag⟩ :=
    preserveMatch op (match_is_application isMatch) probeOp probeFrag
  have allocatedOp : op ∈ allocated.runtimeOperations := allocatedOps ▸ preOp
  have allocatedFrag : ∃ f ∈ allocated.functions, Fragment [.call (.runtime op)] f.body := by
    obtain ⟨f, fMem, frag⟩ := preFrag
    exact ⟨f, allocatedFunctions f fMem, frag⟩
  obtain ⟨beforeOp, _⟩ :=
    projection_step_preserves_match isMatch allocatedOp allocatedFrag projectionStep
  have beforeNonempty : (before.runtimeOperations.filter isClosureMatch).isEmpty = false := by
    have filtered : op ∈ before.runtimeOperations.filter isClosureMatch :=
      Array.mem_filter.mpr ⟨beforeOp, isMatch⟩
    have positive : 0 < (before.runtimeOperations.filter isClosureMatch).size :=
      Array.size_pos_of_mem filtered
    simp [Array.isEmpty, Nat.ne_of_gt positive]

  have anyApplication : allocated.runtimeOperations.any isClosureApplicationOperation = true := by
    obtain ⟨i, lt, opAt⟩ := Array.mem_iff_getElem.mp allocatedOp
    apply Array.any_eq_true.mpr
    exact ⟨i, lt, by rw [opAt]; exact match_is_application isMatch⟩
  have beforeGlobals : before.globals = #[heapStartGlobal, closureObjDecl, closureRemDecl] := by
    rcases (closureProjections_step_globals allocatedGlobals projectionStep).1 with
      ⟨_, installed⟩ | ⟨notInstalled, _⟩
    · exact installed
    · rw [anyApplication] at notInstalled
      cases notInstalled

  have beforeInitializers : before.initializers = s.initializers := by
    obtain ⟨_, projectionInitializers⟩ :=
      closureProjections_step_globals allocatedGlobals projectionStep
    exact projectionInitializers.trans
      (allocatedInitializers.trans (preInitializers.trans rfl))
  have beforeCacheCount : before.cacheGlobalCount = s.cacheGlobalCount := by
    unfold Fir.Wasm.Module.cacheGlobalCount
    rw [beforeInitializers]

  have existingGlobals : existingClosureApplicationGlobals before =
      .ok (ClosureApplicationGlobals.mk (s.cacheGlobalCount + 1) (s.cacheGlobalCount + 2)) := by
    unfold existingClosureApplicationGlobals
    rw [beforeGlobals, beforeCacheCount]
    rfl

  have preTables := FirTalos.Binary.ClosureTables.plainSteps pre (probeModule s) beforePre preSteps
  have allocatorTables := FirTalos.Binary.ClosureTables.step .allocator beforePre allocated allocatorStep
  have projectionTables := FirTalos.Binary.ClosureTables.step .closureProjections allocated before projectionStep
  have descriptors : before.closureDescriptors = s.closureDescriptors := by
    have probeDescriptors : (probeModule s).closureDescriptors = s.closureDescriptors := rfl
    exact (congrArg Prod.snd projectionTables).trans
      ((congrArg Prod.snd allocatorTables).trans
        ((congrArg Prod.snd preTables).trans probeDescriptors))

  exact ⟨before, middle, beforeNonempty, existingGlobals, descriptors, matchStep, midSteps⟩

end FirTalos.Linking
