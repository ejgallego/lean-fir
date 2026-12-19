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

/-- Count edits have no binder slots of their own. -/
theorem rcPrefix_alignment {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {x : FVarId} {steps : List (Bool × Nat)} {tail : LCNF.Code .impure}
    (aligned : ConcreteResidualLocalAlignment context program (rcPrefix x steps tail)) :
    ConcreteResidualLocalAlignment context program tail :=
  aligned.reindexCode (collectEffectiveLocalKindUpdates_rcPrefix program x steps tail).symm

/-- A checked count prefix preserves local alignment. Its following
closure call has a destination at the declared kind and leaves the same
alignment available for the rest of the caller. -/
theorem rcPrefix_call_slot
    {context : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
    {x : FVarId} {decl : LCNF.LetDecl .impure} {steps : List (Bool × Nat)}
    {args : Array (LCNF.Arg .impure)} {kind : AbiKind} {k : LCNF.Code .impure}
    (aligned : ConcreteResidualLocalAlignment context program (rcPrefix x steps (.let decl k)))
    (call : decl.value = .fvar x args)
    (checked : checkedAbiKind decl.type = .ok kind) :
    getLocal context decl.fvarId = .ok (.localGet decl.fvarId, kind) ∧
      ConcreteResidualLocalAlignment context program k := by
  have atCall : ConcreteResidualLocalAlignment context program (.let decl k) :=
    rcPrefix_alignment aligned
  have effective : effectiveLetValueKind program decl = .ok kind := by
    simp [effectiveLetValueKind, letValueKind, call, checked,
      Bind.bind, Except.bind, pure, Except.pure]
  exact ⟨atCall.letHead effective, atCall.letContinuation effective⟩

/-- Both `let` destinations of a generated PAP–RC-prefix–closure-call pipeline
resolve in the supported function's compiler context to `.localGet` at their
declared ABI kinds, preserving alignment for any continuation. -/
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
      getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind) ∧
      ConcreteResidualLocalAlignment context program k := by
  have aligned := spec.residualLocalAlignment
  have papEffective : effectiveLetValueKind program pap = .ok papKind := by
    simp [effectiveLetValueKind, letValueKind, producer, papKindEq,
      Bind.bind, Except.bind, pure, Except.pure]
  have papSlot := aligned.letHead papEffective
  exact ⟨papSlot, rcPrefix_call_slot (aligned.letContinuation papEffective) call callKindEq⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
