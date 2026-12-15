import FirBlueprint.Targets.UnifiedFragmentPreservationCore
import FirBlueprint.Targets.InputPromotion
import FirBlueprint.Targets.ObjectBoundary

/-! Lifting `encodeTagged` across an arbitrary warm `ExecutionState` without
assuming an initial store. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open NamedEntry PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Any successful `encodeTagged` step on a store satisfying `ExecutionState`
for a fixed semantic runtime extends the refinement witness, keeps closure
allocations persistent, leaves the semantic runtime frame unchanged, and
establishes `PhysicalValueRel` at both `.tobject` and `.tagged` for the
resulting word. -/
theorem warm_promote
    {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {st : Wasm.Store Host} {w : RefinementWitness} {before reserve : Nat}
    {payload : UInt64} {heap : MemoryState} {word : Word32}
    (state : ExecutionState provider runtime st w before)
    (encoded : encodeTagged st.host.runtime.heap payload = .ok (heap, word))
    (budget : heap.AddressSpaceBudget reserve) :
    ∃ w',
      w.Extends w' ∧
      ClosureAllocationsPersistent w w' ∧
      ExecutionState provider runtime (replaceHeap st heap) w' reserve ∧
      PhysicalValueRel w' .tobject (.i32 (UInt32.ofNat word.value))
        (.object (.tagged payload)) ∧
      PhysicalValueRel w' .tagged (.i32 (UInt32.ofNat word.value))
        (.object (.tagged payload)) := by
  obtain ⟨w', ext, persist, heapRel, valRel⟩ :=
    encodeTagged_liveHeapRel_extends st.host.runtime.heap heap w runtime
      payload word state.related.heap encoded
  refine ⟨w', ext, persist, ?_, .word32 valRel,
    .word32 valRel.tobject_tagged_to_tagged⟩
  refine {
    related := {
      heap := heapRel
      globals := state.related.globals.witnessExtension ext
      world := state.related.world
      trace := state.related.trace.witnessExtension ext }
    objects := state.objects
    installed := state.installed
    clear := rfl
    tables := ⟨ext.closureDispatch.trans state.tables.dispatch,
      state.tables.descriptors.trans ext.closureDescriptors.symm⟩
    budget }

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
