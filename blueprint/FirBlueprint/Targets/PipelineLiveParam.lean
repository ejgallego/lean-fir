import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Lower
import FirBlueprint.Targets.RcFlowTail

/-! A parameter supplied as a `.fvar` argument to a closure application inside a
`let`-`rcPrefix`-`let` pipeline cannot be erased by the compiler's effective
parameter analysis. -/

open Lean Lean.Compiler Fir.Wasm
open private fvarUsesOnlyAtErasedParametersAux letValueUsesOnlyAtErasedParametersAux
  from Fir.Wasm.Lower

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem fvarUsesOnlyAtErasedParametersAux_let_fvar_arg_false
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked closure : FVarId)
    (decl : LCNF.LetDecl .impure) (args : Array (LCNF.Arg .impure))
    (k : LCNF.Code .impure)
    (call : decl.value = .fvar closure args)
    (mem : .fvar tracked ∈ args) :
    fvarUsesOnlyAtErasedParametersAux program fuel visited tracked (.let decl k) = false := by
  have ref : argsReferenceFVar tracked args = true :=
    Array.any_eq_true'.mpr ⟨.fvar tracked, mem, by simp [argReferencesFVar, sameFVar]⟩
  simp [fvarUsesOnlyAtErasedParametersAux, call,
    letValueUsesOnlyAtErasedParametersAux, letValueReferencesFVar, ref]

private theorem fvarUsesOnlyAtErasedParametersAux_rcPrefix_false
    (program : Fir.LeanIR.ImpureProgram) (fuel : Nat)
    (visited : List (Name × Name)) (tracked x : FVarId)
    (steps : List (Bool × Nat)) (tail : LCNF.Code .impure)
    (tailFalse : fvarUsesOnlyAtErasedParametersAux program fuel visited tracked tail = false) :
    fvarUsesOnlyAtErasedParametersAux program fuel visited tracked (rcPrefix x steps tail) =
      false := by
  induction steps with
  | nil => exact tailFalse
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change fvarUsesOnlyAtErasedParametersAux program fuel visited tracked
            (.inc x count true false (rcPrefix x rest tail)) = false
          simp [fvarUsesOnlyAtErasedParametersAux, ih]
      | false =>
          change fvarUsesOnlyAtErasedParametersAux program fuel visited tracked
            (.dec x count true false none (rcPrefix x rest tail)) = false
          simp [fvarUsesOnlyAtErasedParametersAux, ih]

/-- A parameter passed as a `.fvar` argument to a closure application inside a
`let`-`rcPrefix`-`let` pipeline cannot be classified as an erased-only
parameter by the compiler's structural analysis. -/
theorem pipelineLiveParam_not_erasedOnly
    {program : Fir.LeanIR.ImpureProgram}
    {entry : LCNF.Decl .impure} {param : LCNF.Param .impure}
    {pap decl : LCNF.LetDecl .impure} {steps : List (Bool × Nat)}
    {k : LCNF.Code .impure} {args : Array (LCNF.Arg .impure)}
    (body : entry.value = .code (.let pap (rcPrefix pap.fvarId steps (.let decl k))))
    (call : decl.value = .fvar pap.fvarId args)
    (mem : .fvar param.fvarId ∈ args) :
    erasedOnlyParameter program entry param = false := by
  have bodyFalse :
      fvarUsesOnlyAtErasedParameters program param.fvarId
        (.let pap (rcPrefix pap.fvarId steps (.let decl k))) = false := by
    unfold fvarUsesOnlyAtErasedParameters
    simp [fvarUsesOnlyAtErasedParametersAux,
      fvarUsesOnlyAtErasedParametersAux_rcPrefix_false _ _ _ _ _ _ _
        (fvarUsesOnlyAtErasedParametersAux_let_fvar_arg_false _ _ _ _ _ _ _ _ call mem)]
  simp [erasedOnlyParameter, body, bodyFalse]

/-- Because a `.fvar` argument supplied to a closure application cannot be
erased, `declarationParamKind?` preserves its declared non-void ABI kind. -/
theorem pipelineLiveParam_declarationParamKind?
    {program : Fir.LeanIR.ImpureProgram}
    {entry : LCNF.Decl .impure} {param : LCNF.Param .impure}
    {pap decl : LCNF.LetDecl .impure} {steps : List (Bool × Nat)}
    {k : LCNF.Code .impure} {args : Array (LCNF.Arg .impure)}
    {kind : AbiKind}
    (body : entry.value = .code (.let pap (rcPrefix pap.fvarId steps (.let decl k))))
    (call : decl.value = .fvar pap.fvarId args)
    (mem : .fvar param.fvarId ∈ args)
    (declared : abiKind? param.type = .ok (some kind)) :
    declarationParamKind? program entry param = some kind := by
  have notErased := pipelineLiveParam_not_erasedOnly (program := program) body call mem
  simp [declarationParamKind?, declared, notErased]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
