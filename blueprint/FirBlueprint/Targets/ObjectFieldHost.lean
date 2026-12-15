import FirBlueprint.Targets.ObjectTestHost

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open private clearFailure_eq_self from FirBlueprint.Targets.ObjectTestHost

/-- Binding the `project` closure at `addr` with capture kinds `#[.tobject]`
fixes `w.descriptors.lookup? addr = some (.closure `project 2 #[.tobject])`
regardless of `w0`, so `ClosureApplicationRel.descriptor` forces
`ks = #[.tobject]` without any extra hypothesis on `w0`. Together with a clear
host failure channel, `closureProjStep_of_capture_refines` then evaluates the
host projection step on `st` and returns a physical lane refining
`(pair a b).left` at `.tobject`. -/
theorem field_host_proj
    {w0 : RefinementWitness} {addr : Word32} {a b : UInt64}
    {st : Wasm.Store Host} {application : ClosureApplication}
    {ks : Array AbiKind}
    (app : st.host.closureApplication? = some application)
    (rel : ClosureApplicationRel (w0.bindClosure 0 addr `project 2 #[.tobject])
      application addr `project 2 ks #[(pair a b).left])
    (clear : st.host.failure? = none) :
    ks = #[.tobject] ∧
      ∃ x,
        closureProjStep `project 2 1 0 .tobject st [.i32 (UInt32.ofNat addr.value)] =
          .Return [x] st ∧
        PhysicalValueRel (w0.bindClosure 0 addr `project 2 #[.tobject]) .tobject x
          (pair a b).left := by
  have hks : ks = #[.tobject] := by
    have hDesc := rel.descriptor
    rw [w0.lookup_bindClosure_descriptor 0 addr `project 2 #[.tobject]] at hDesc
    exact (AllocationDescriptor.closure.inj (Option.some.inj hDesc)).2.2.symm
  subst hks
  obtain ⟨lane, hStep, hVal⟩ :=
    closureProjStep_of_capture_refines
      (fixed := 1) (index := 0) (actualKind := .tobject) (expectedKind := .tobject)
      (value := (pair a b).left)
      app rel rfl rfl rfl rfl
  rw [clearFailure_eq_self clear] at hStep
  exact ⟨rfl, physicalOfLane lane, hStep, hVal⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
