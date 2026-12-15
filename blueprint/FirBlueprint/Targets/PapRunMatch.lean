import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.WarmApplication
import FirBlueprint.Targets.ObjectTestHost
import FirBlueprint.Targets.PairRetention

/-! Concrete host-step lemmas for the closure-dispatch matchers on the live
singleton closure state `q.liveHeap q.owners` for any balanced `PairProgram`
invocation `q` (covering both unique `q.owners = 1` and shared `q.owners > 1`):
a read-only miss at zero captures (`closureMatchesStep `project 2 0`) and a
consuming hit at one capture (`closureMatchesStep `project 2 1`), derived
directly from runtime refinement, `q.take_retainCapacity`, and
`q.take_singleton`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

open private clearFailure_eq_self
  from FirBlueprint.Targets.WarmApplication

/-- Testing the live singleton closure `q.liveHeap q.owners` at zero captures
misses without altering the store, for any balanced owner count `q.owners ≥ 1`. -/
theorem pap_closureMatches_zero_miss
    (q : Invocation)
    {provider : ConcreteExternalImpl}
    {counted : Wasm.Store Host} {w : RefinementWitness} {addr : Word32}
    (state : ExecutionState provider (q.liveHeap q.owners) counted w 0)
    (mapped : w.locations.lookup? 0 = some addr) :
    closureMatchesStep `project 2 0 counted [.i32 (UInt32.ofNat addr.value)] =
      .Return [.i32 0] counted := by
  have miss :=
    closureMatchesStep_miss_of_refines
      (initial := counted) (witness := w) (runtime := q.liveHeap q.owners)
      (location := 0) (address := addr)
      (cell := { semanticClosureCell `project 2 #[q.left] with rc := q.owners })
      (function := `project) (arity := 2) (captures := #[q.left])
      (expectedFunction := `project) (expectedArity := 2) (expectedFixed := 0)
      state.related state.tables.dispatch state.tables.descriptors.symm
      mapped rfl rfl rfl rfl
  rwa [clearFailure_eq_self state.clear] at miss

/-- Testing the live singleton closure `q.liveHeap q.owners` at one capture
hits, records the application snapshot for `addr`, clears failure, consumes the
closure cell into `q.consumed` (both unique `q.owners = 1` and shared
`q.owners > 1`), frames the non-heap store components, and preserves the heap
cursor. -/
theorem pap_closureMatches_one_hit
    (q : Invocation)
    {provider : ConcreteExternalImpl}
    {counted : Wasm.Store Host} {w : RefinementWitness} {addr : Word32}
    (state : ExecutionState provider (q.liveHeap q.owners) counted w 0)
    (mapped : w.locations.lookup? 0 = some addr) :
    ∃ final application kinds,
      closureMatchesStep `project 2 1 counted [.i32 (UInt32.ofNat addr.value)] =
        .Return [.i32 1] final ∧
      final.host.closureApplication? = some application ∧
      final.host.failure? = none ∧
      ClosureApplicationRel w application addr `project 2 kinds #[q.left] ∧
      ConcreteRuntimeRel final.host.runtime w q.consumed ∧
      ClosureMatchStoreFrame counted final ∧
      final.host.runtime.heap.heapCursor = counted.host.runtime.heap.heapCursor := by
  obtain ⟨final, application, kinds, step, appEq, appRel, rtRel, _cap, cursor, frame⟩ :=
    closureMatchesStep_hit_of_refines
      (initial := counted) (witness := w) (runtime := q.liveHeap q.owners)
      (nextRuntime := q.consumed)
      (location := 0) (address := addr)
      (cell := { semanticClosureCell `project 2 #[q.left] with rc := q.owners })
      (function := `project) (arity := 2) (captures := #[q.left])
      (expectedFunction := `project) (expectedArity := 2) (expectedFixed := 1)
      state.related state.tables.dispatch state.tables.descriptors.symm
      mapped rfl rfl rfl rfl q.take_retainCapacity q.take_singleton
  exact ⟨final, application, kinds, step, appEq, frame.failureClear, appRel, rtRel, frame, cursor⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
