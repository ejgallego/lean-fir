module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.HostedClosureStart
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.HostedClosureStart

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Fir.Wasm Fir.Wasm.Emit
open Fir.Compiler.Coverage (Fragment)
open Fir.Wasm.Emit.ResidentRuntime (isClosureMatch)
open FirTalos.Linker (bind_ok probeModule)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps)
open private heapStartGlobal from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentRuntime (existingClosureApplicationGlobals)
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk)
open Fir.Wasm.Emit.ResidentRuntime (isClosureApplicationOperation)
open private availableClosedApp_split applySteps_append_ok applySteps_preAlloc
  probe_runtime_fragment allocator_step_globals closureProjections_step_globals
  projection_step_preserves_match match_is_application
  from FirTalos.Binary.HostedClosureStart
open FirTalos.Linking (midPreCacheSteps)
open private internalizeOperationsUnchecked_stay from FirTalos.Binary.HostedClosureStart
open Fir.Wasm.Emit.ResidentRuntime (internalizeClosureProjections)
open private installClosureApplicationGlobals from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (isClosureApplicationOperation)
open Fir.Wasm.Emit.ResidentRuntime (validateOutput)

private theorem allocator_step_recycler {m out : Fir.Wasm.Module}
    (empty : m.globals = #[])
    (ok : applyStep false .allocator m = .ok out) :
    FirTalos.Binary.HelperStays.Has out.functions
      [ResidentAllocator.recycleFunction m.cacheGlobalCount] := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentAllocator.install at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  peel ok
  all_goals
    cases ok
    intro f hf
    have hfEq : f = ResidentAllocator.recycleFunction m.cacheGlobalCount :=
      List.mem_singleton.mp hf
    subst f
    exact ⟨_, Array.mem_append_right _ (by simp [ResidentAllocator.functions, empty]),
      FirTalos.Binary.HelperStays.Same.refl _⟩

private theorem closureProjections_stay {m out : Fir.Wasm.Module}
    (ok : applyStep false .closureProjections m = .ok out) :
    FirTalos.Binary.HelperStays.Stay m.functions out.functions := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold internalizeClosureProjections at ok
  cases hHas : m.runtimeOperations.any isClosureApplicationOperation with
  | true =>
      rw [hHas] at ok
      simp only [↓reduceIte] at ok
      peel ok
      unfold validateOutput at ok
      cases ok
      have hStay := internalizeOperationsUnchecked_stay (by assumption)
      simpa [installClosureApplicationGlobals] using hStay
  | false =>
      rw [hHas] at ok
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      peel ok
      unfold validateOutput at ok
      cases ok
      have hStay := internalizeOperationsUnchecked_stay (by assumption)
      simpa [installClosureApplicationGlobals] using hStay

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
      FirTalos.Binary.HelperStays.Has before.functions
        [ResidentAllocator.recycleFunction (s.cacheGlobalCount)] ∧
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
  have beforePreCacheCount : beforePre.cacheGlobalCount = s.cacheGlobalCount := by
    have initEq : beforePre.initializers = s.initializers := by
      calc
        beforePre.initializers = (probeModule s).initializers := preInitializers
        _ = s.initializers := rfl
    unfold Fir.Wasm.Module.cacheGlobalCount
    rw [initEq]
  obtain ⟨allocatedGlobals, allocatedInitializers, allocatedOps, allocatedFunctions⟩ :=
    allocator_step_globals beforePreEmpty allocatorStep
  have allocatorRecycler := allocator_step_recycler beforePreEmpty allocatorStep
  rw [beforePreCacheCount] at allocatorRecycler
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
  have projectionStay := closureProjections_stay projectionStep
  obtain ⟨recycleAllocated, recycleAllocatedMem, recycleSameAllocated⟩ :=
    allocatorRecycler _ (List.mem_singleton_self _)
  obtain ⟨recycleAfterProjection, recycleMem, recycleSame⟩ :=
    projectionStay _ recycleAllocatedMem
      (recycleSameAllocated.settled (FirTalos.Binary.HelperStays.recycle_settled _))
  have recyclerHas : FirTalos.Binary.HelperStays.Has before.functions
      [ResidentAllocator.recycleFunction (s.cacheGlobalCount)] := by
    intro f hf
    have hfEq : f = ResidentAllocator.recycleFunction (s.cacheGlobalCount) :=
      List.mem_singleton.mp hf
    subst f
    exact ⟨recycleAfterProjection, recycleMem, recycleSameAllocated.trans recycleSame⟩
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

  exact ⟨before, middle, beforeNonempty, existingGlobals, descriptors,
    recyclerHas, matchStep, midSteps⟩

end FirTalos.Linking
