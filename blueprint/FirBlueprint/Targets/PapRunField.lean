import FirBlueprint.Targets.PapSnapshotField
import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteRuntime

/-! Concrete closure-capture projection step for `PairProgram.Invocation` from an
arbitrary `ClosureApplicationRel` snapshot, recovering the exact captured lane
at slot `0` and its `.tobject` `PhysicalValueRel` refinement without assuming
equal physical representations for equal tagged payloads. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Given a `ClosureApplicationRel` snapshot for `project` capturing `#[q.left]`
installed in a failure-free host store `final`, projecting capture `0` at
`.tobject` returns `physicalOfLane lane` for the snapshot's slot-`0` lane without
modifying `final`, and that physical value refines `q.left` at `.tobject`. -/
theorem closureProj_field_of_application
    (q : Invocation) {w : RefinementWitness} {application : ClosureApplication}
    {addr : Word32} {kinds : Array AbiKind} {final : Wasm.Store Host}
    (appRel : ClosureApplicationRel w application addr `project 2 kinds #[q.left])
    (appFound : final.host.closureApplication? = some application)
    (clear : final.host.failure? = none) :
    ∃ lane x,
      application.captures[0]? = some lane ∧
      x = physicalOfLane lane ∧
      closureProjStep `project 2 1 0 .tobject final [.i32 (UInt32.ofNat addr.value)] =
        .Return [x] final ∧
      PhysicalValueRel w .tobject x q.left := by
  obtain ⟨lane, laneAt, step, val⟩ :=
    snapshot_field (i := 0) (v := q.left) appFound appRel rfl (.tobject _)
  rw [clearFailure_of_none clear] at step
  exact ⟨lane, physicalOfLane lane, laneAt, rfl, step, val⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
