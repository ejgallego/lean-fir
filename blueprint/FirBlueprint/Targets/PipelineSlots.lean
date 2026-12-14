import FirBlueprint.Targets.RcFlowTail
import FirTalos.ConcreteResidualLocalAlignment

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem collectEffectiveLocalKindUpdates_rcPrefix
    (program : Fir.LeanIR.ImpureProgram) (x : FVarId)
    (steps : List (Bool × Nat)) (tail : LCNF.Code .impure) :
    collectEffectiveLocalKindUpdates program (rcPrefix x steps tail) =
      collectEffectiveLocalKindUpdates program tail := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change collectEffectiveLocalKindUpdates program
            (.inc x count true false (rcPrefix x rest tail)) =
            collectEffectiveLocalKindUpdates program tail
          rw [collectEffectiveLocalKindUpdates]
          exact ih
      | false =>
          change collectEffectiveLocalKindUpdates program
            (.dec x count true false none (rcPrefix x rest tail)) =
            collectEffectiveLocalKindUpdates program tail
          rw [collectEffectiveLocalKindUpdates]
          exact ih

/-- Both `let` destinations of a generated PAP–RC-prefix–closure-call pipeline
resolve in the supported function's compiler context to `.localGet` at their
declared ABI kinds. -/
theorem projection_generated_slots
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {pap decl : LCNF.LetDecl .impure} {steps : List (Bool × Nat)}
    {k : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {name : Name} {fixed args : Array (LCNF.Arg .impure)}
    {papKind callKind : AbiKind}
    (spec : ConcreteSupportedFunction program context
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))) sm sf target hosts)
    (producer : pap.value = .pap name fixed)
    (call : decl.value = .fvar pap.fvarId args)
    (papKindEq : checkedAbiKind pap.type = .ok papKind)
    (callKindEq : checkedAbiKind decl.type = .ok callKind) :
    getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind) ∧
      getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind) := by
  have aligned := spec.residualLocalAlignment
  have papEffective : effectiveLetValueKind program pap = .ok papKind := by
    simp [effectiveLetValueKind, letValueKind, producer, papKindEq,
      Bind.bind, Except.bind, pure, Except.pure]
  have papSlot := aligned.letHead papEffective
  have afterPap := aligned.letContinuation papEffective
  have atCall : ConcreteResidualLocalAlignment context program (.let decl k) :=
    afterPap.reindexCode
      (collectEffectiveLocalKindUpdates_rcPrefix program pap.fvarId steps (.let decl k)).symm
  have callEffective : effectiveLetValueKind program decl = .ok callKind := by
    simp [effectiveLetValueKind, letValueKind, call, callKindEq,
      Bind.bind, Except.bind, pure, Except.pure]
  have callSlot := atCall.letHead callEffective
  exact ⟨papSlot, callSlot⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
