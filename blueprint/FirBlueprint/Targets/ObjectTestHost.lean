import FirBlueprint.Targets.ObjectPhysicalErasure

/-! Concrete host-step lemmas for the closure-dispatch matchers on the live
singleton closure state `(pair a b).liveHeap 1`: a read-only miss at zero
captures (`closureMatchesStep `project 2 0`) and a consuming hit at one capture
(`closureMatchesStep `project 2 1`), derived directly from runtime refinement
and `Shape.take_closure` without resolution premises. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem clearFailure_eq_self {st : Wasm.Store Host}
    (clear : st.host.failure? = none) :
    clearFailure st = st := by
  cases st
  cases ‹Host›
  dsimp only at clear
  subst clear
  rfl

/-- Testing the live singleton closure at zero captures misses without altering
the store. -/
theorem closureMatches_zero_miss
    {provider : ConcreteExternalImpl} {a b : UInt64}
    {st : Wasm.Store Host} {w : RefinementWitness} {addr : Word32}
    (state : ExecutionState provider ((pair a b).liveHeap 1) st w 0)
    (mapped : w.locations.lookup? 0 = some addr) :
    closureMatchesStep `project 2 0 st [.i32 (UInt32.ofNat addr.value)] =
      .Return [.i32 0] st := by
  have miss :=
    closureMatchesStep_miss_of_refines
      (initial := st) (witness := w) (runtime := (pair a b).liveHeap 1)
      (location := 0) (address := addr)
      (cell := { semanticClosureCell `project 2 #[(pair a b).left] with rc := 1 })
      (function := `project) (arity := 2) (captures := #[(pair a b).left])
      (expectedFunction := `project) (expectedArity := 2) (expectedFixed := 0)
      state.related state.tables.dispatch state.tables.descriptors.symm
      mapped rfl rfl rfl rfl
  rwa [clearFailure_eq_self state.clear] at miss

/-- Testing the live singleton closure at one capture hits, records the
application snapshot for `addr`, consumes the closure cell into
`(pair a b).consumed`, frames the non-heap store components, and preserves the
heap cursor. -/
theorem closureMatches_one_hit
    {provider : ConcreteExternalImpl} {a b : UInt64}
    {st : Wasm.Store Host} {w : RefinementWitness} {addr : Word32}
    (state : ExecutionState provider ((pair a b).liveHeap 1) st w 0)
    (mapped : w.locations.lookup? 0 = some addr) :
    ∃ next application kinds,
      closureMatchesStep `project 2 1 st [.i32 (UInt32.ofNat addr.value)] =
        .Return [.i32 1] next ∧
      next.host.closureApplication? = some application ∧
      ClosureApplicationRel w application addr `project 2 kinds #[(pair a b).left] ∧
      ConcreteRuntimeRel next.host.runtime w (pair a b).consumed ∧
      ClosureMatchStoreFrame st next ∧
      next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor := by
  obtain ⟨next, application, kinds, step, appEq, appRel, rtRel, _cap, cursor, frame⟩ :=
    closureMatchesStep_hit_of_refines
      (initial := st) (witness := w) (runtime := (pair a b).liveHeap 1)
      (nextRuntime := (pair a b).consumed)
      (location := 0) (address := addr)
      (cell := { semanticClosureCell `project 2 #[(pair a b).left] with rc := 1 })
      (function := `project) (arity := 2) (captures := #[(pair a b).left])
      (expectedFunction := `project) (expectedArity := 2) (expectedFixed := 1)
      state.related state.tables.dispatch state.tables.descriptors.symm
      mapped rfl rfl rfl rfl (pair a b).take_retainCapacity (take_closure a b)
  exact ⟨next, application, kinds, step, appEq, appRel, rtRel, frame, cursor⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
