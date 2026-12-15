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

private theorem clearFailure_eq_self {st : Wasm.Store Host}
    (clear : st.host.failure? = none) :
    clearFailure st = st := by
  cases st
  cases ‹Host›
  dsimp only at clear
  subst clear
  rfl

private theorem refines_tobject_of_valueRel_tagged
    {w : RefinementWitness} {k : AbiKind} {lane : LaneValue} {payload : UInt64}
    (related : ValueRel w k lane (.object (.tagged payload))) :
    k.refines .tobject = true := by
  cases related <;> rfl

/-- From any live singleton closure state `(pair a b).liveHeap 1` with location
`0` mapped at `addr`, the concrete host executes the zero-capture miss without
changing `live`, consumes the closure on the one-capture hit into `final`,
projects capture `0` at `.tobject` from the saved application snapshot with a
value refining `(pair a b).left`, preserves `ExecutionState` for
`(pair a b).consumed` under the same witness `w`, and keeps the heap cursor
unchanged. -/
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
      final.host.runtime.heap.heapCursor = live.host.runtime.heap.heapCursor := by
  have miss := closureMatches_zero_miss (a := a) (b := b) state mapped
  obtain ⟨final, app, ks, hit, found, appRel, post, frame, same⟩ :=
    closureMatches_one_hit (a := a) (b := b) state mapped
  have hSize : 0 < ks.size := by
    rw [appRel.captureKindsSize]
    simp
  have hKindAt : ks[0]? = some ks[0] :=
    Array.getElem?_eq_getElem hSize
  obtain ⟨_, _, hCaptureRel⟩ :=
    appRel.captures 0 ks[0] (pair a b).left hKindAt rfl
  have hRefines : ks[0].refines .tobject = true :=
    refines_tobject_of_valueRel_tagged hCaptureRel
  obtain ⟨lane, hProj, hVal⟩ :=
    closureProjStep_of_capture_refines
      (fixed := 1) (index := 0) (actualKind := ks[0]) (expectedKind := .tobject)
      (value := (pair a b).left)
      found appRel rfl hKindAt hRefines rfl
  rw [clearFailure_eq_self frame.failureClear] at hProj
  have consumed := consumed_executionState state frame same post
  exact ⟨final, physicalOfLane lane, miss, hit, hProj, hVal, consumed, same⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
