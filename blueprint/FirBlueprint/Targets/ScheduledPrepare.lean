import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairValidation
import FirBlueprint.Targets.PapInitialState
import FirBlueprint.Targets.WarmPreparation
import FirBlueprint.Targets.WarmCache
import FirBlueprint.Targets.UnifiedReuseClosureExtension
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open ObjectBoundary.Shape

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

private theorem scheduledPrepare_cacheFacts
    (q : Invocation) {sym : Fir.Wasm.Module}
    (lowered : lowerSupported q.source = .ok sym) :
    LazyCacheValidationFacts sym := by
  have empty : sym.initializers = #[] :=
    (LazyCacheGeneratedEnvironment.initializers_of_lower
      (LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered)).trans
      (pair_cache q.first q.steps)
  constructor
  · rw [empty]
    rfl
  · intro _ h
    simp [empty] at h

/-- For an arbitrary invocation `q`, checked compilation of `q.source`,
concrete external provider, and sharing flag `share`, preparing both tagged
arguments from `initialStore compiled.symbolic compiled.target.wasmModule provider`
succeeds with exact cursor advance and aliasing characterization while
retaining a 40-byte reserve, closure ABI alignment, module closure tables,
`.tobject` physical refinement for `q.left` and `q.right`, and the lazy-cache
global relation. -/
theorem scheduled_prepare
    (q : Invocation) {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation q.source = .ok compiled)
    (provider : ConcreteExternalImpl) (share : Bool) :
    let start := initialStore compiled.symbolic compiled.target.wasmModule provider
    ∃ (heap : MemoryState) (x y : Word32) (w : RefinementWitness),
      prepareTags start.host.runtime.heap share q.a q.b = .ok (heap, x, y) ∧
      heap.heapCursor = start.host.runtime.heap.heapCursor + inputBytes share q.a q.b ∧
      (x = y ↔ q.a = q.b ∧ (share = true ∨ q.a.toNat ≤ maxImmediatePayload)) ∧
      ExecutionState provider {} (replaceHeap start heap) w 40 ∧
      ClosureAllocationsAbiAligned q.source w ∧
      w.closureDispatch = compiled.symbolic.closureDispatch ∧
      w.closureDescriptors = compiled.symbolic.closureDescriptors ∧
      PhysicalValueRel w .tobject (physicalOfLane (.word32 x)) q.left ∧
      PhysicalValueRel w .tobject (physicalOfLane (.word32 y)) q.right ∧
      LazyCacheGlobalsRel w compiled.symbolic {} (replaceHeap start heap) := by
  dsimp only
  let start := initialStore compiled.symbolic compiled.target.wasmModule provider
  have fit : heapBase + (inputBytes share q.a q.b + 40) ≤ wordModulus :=
    Nat.le_trans (Nat.add_le_add_left (input_cost share q.a q.b).1 heapBase) (by decide)
  obtain ⟨lowered, _, adapted, _⟩ := compilationEquations checked
  obtain ⟨initial, aligned⟩ :=
    papInitial_state compiled.symbolic compiled.target.wasmModule q.source provider
      (inputBytes share q.a q.b + 40) fit
  have initCache :
      LazyCacheGlobalsRel
        (initialWitness compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors)
        compiled.symbolic {} start :=
    LazyCacheGlobalsRel.adaptedInitial
      (scheduledPrepare_cacheFacts q lowered) adapted
      (initialWitness compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors)
      provider
  obtain ⟨heap, x, y, w, prep, cursor, same, ext, keep, ready, left, right⟩ :=
    prepare_tags share q.a q.b initial
  obtain ⟨cached, abi⟩ := warm_cache (heap := heap) initCache aligned keep ext
  refine ⟨heap, x, y, w, prep, cursor, same, ready, abi,
    ext.closureDispatch, ext.closureDescriptors, left, right, cached⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
