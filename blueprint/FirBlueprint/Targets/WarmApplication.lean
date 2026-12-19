import FirBlueprint.Targets.ObjectTestHost
import FirBlueprint.Targets.ObjectConsumeFrame

/-! Warm-state closure application path from an arbitrary live singleton closure
`ExecutionState`: zero-capture miss, consuming one-capture hit, typed `.tobject`
capture projection (via `AbiKind.refines` from `ValueRel` on the tagged capture),
post-consumption `ExecutionState`, and preserved heap cursor, without assuming a
fixed witness constructor or physical uniqueness. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- From any live singleton closure state `(pair a b).liveHeap 1` with location
`0` mapped at `addr`, the concrete host executes the zero-capture miss without
changing `live`, consumes the closure on the one-capture hit into `final`,
projects capture `0` at `.tobject` from the saved application snapshot with a
value refining `(pair a b).left`, preserves `ExecutionState` for
`(pair a b).consumed` under the same witness `w`, and preserves the store frame
and heap cursor. -/
theorem warm_application
    {provider : ConcreteExternalImpl} {a b : UInt64}
    {live : Wasm.Store Host} {w : RefinementWitness} {addr : Word32}
    (state : ExecutionState provider ((pair a b).liveHeap 1) live w 0)
    (mapped : w.locations.lookup? 0 = some addr) :
    ∃ final x,
      closureMatchesStep `project 2 0 live [.i32 (UInt32.ofNat addr.value)] =
        .Return [.i32 0] live ∧
      closureMatchesStep `project 2 1 live [.i32 (UInt32.ofNat addr.value)] =
        .Return [.i32 1] final ∧
      closureProjStep `project 2 1 0 .tobject final [.i32 (UInt32.ofNat addr.value)] =
        .Return [x] final ∧
      PhysicalValueRel w .tobject x (pair a b).left ∧
      ExecutionState provider (pair a b).consumed final w 0 ∧
      ClosureMatchStoreFrame live final ∧
      final.host.runtime.heap.heapCursor = live.host.runtime.heap.heapCursor := by
  have miss := closureMatches_zero_miss (a := a) (b := b) state mapped
  obtain ⟨final, app, ks, hit, found, appRel, post, frame, same⟩ :=
    closureMatches_one_hit (a := a) (b := b) state mapped
  obtain ⟨lane, _, hProj, hVal⟩ :=
    PapTargets.snapshot_field (i := 0) (v := (pair a b).left) found appRel rfl (.tobject _)
  rw [PapTargets.clearFailure_of_none frame.failureClear] at hProj
  have consumed := consumed_executionState state frame same post
  exact ⟨final, physicalOfLane lane, miss, hit, hProj, hVal, consumed, frame, same⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
