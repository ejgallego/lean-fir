import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.WarmApplication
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

open private clearFailure_eq_self refines_tobject_of_valueRel_tagged
  from FirBlueprint.Targets.WarmApplication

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
  have hSize : 0 < kinds.size := by
    rw [appRel.captureKindsSize]
    simp
  have hKindAt : kinds[0]? = some kinds[0] :=
    Array.getElem?_eq_getElem hSize
  obtain ⟨lane, hLaneAt, hCaptureRel⟩ :=
    appRel.captures 0 kinds[0] q.left hKindAt rfl
  have hRefines : kinds[0].refines .tobject = true :=
    refines_tobject_of_valueRel_tagged hCaptureRel
  have hCapSize : application.captures.size = 1 :=
    appRel.capturesSize
  have hAddrEq : (addr == addr) = true := by
    change (addr.value == addr.value) = true
    simp
  have hProjApp : application.project addr `project 2 1 0 .tobject = .ok lane := by
    unfold ClosureApplication.project
    simp only [appRel.objectEq, appRel.functionEq, appRel.arityEq,
      hCapSize, appRel.captureKindsEq, hAddrEq, beq_self_eq_true,
      Bool.and_true, Nat.zero_lt_one, ↓reduceIte, hKindAt, hRefines, hLaneAt,
      pure, Except.pure]
  have hStep :
      closureProjStep `project 2 1 0 .tobject final [.i32 (UInt32.ofNat addr.value)] =
        .Return [physicalOfLane lane] final := by
    unfold closureProjStep
    simp only [clearFailure_eq_self clear, appFound, Word32.ofUInt32_ofNat_value, hProjApp]
  exact ⟨lane, physicalOfLane lane, hLaneAt, rfl, hStep,
    (physicalOfLane_related hCaptureRel).ofRefines hRefines⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
